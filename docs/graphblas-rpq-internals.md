# GraphBLAS: маски, представления разреженности и AUTO в операциях RPQ

Разбор исходников upstream SuiteSparse:GraphBLAS на коммите
[`be04a0e42b4f074fac159ead9d5840880b2704cd`](https://github.com/DrTimothyAldenDavis/GraphBLAS/commit/be04a0e42b4f074fac159ead9d5840880b2704cd).
Дата исследования: 2026-12-11. Все ссылки ниже закреплены на этом коммите,
а не на подвижной ветке. Исходники получены из upstream и проверены локально
через `git rev-parse HEAD`. Это исследование кода; измерений конкретного
набора RPQ-запросов в нём нет.

## Что подтверждено кодом

1. Маленькая sparse/hypersparse-маска действительно может ограничить
   вычисление eWiseUnion обходом маски и поисками в операндах. Но это не
   универсальная гарантия стоимости всей операции: остаются подготовка входов,
   отображение векторов, возможная поздняя маска и обновление старого результата.
2. При смешении форматов GraphBLAS не приводит автоматически оба операнда
   к одному уровню разреженности. Есть разные ядра для сочетаний форматов;
   промежуточный результат выбирается отдельно, после чего может ещё
   преобразоваться согласно настройкам выходной матрицы.
3. Преобразования иногда полностью пересоздают структуру и массив значений,
   но не всегда: sparse ↔ hypersparse обычно меняет только указатели векторов,
   а переход к full может просто удалить индексные массивы.
4. AUTO — набор эвристик, а не перебор и измерение всех алгоритмов.
   Сначала учитываются CSR/CSC и транспонирование, затем выбирается семейство
   умножения, его вариант и аккумулятор, затем factory/JIT/generic-ядро.

Ниже разобраны условия и исключения, на которых основаны эти выводы.

## Обозначения и связь с RPQ

В исходниках GraphBLAS выход почти везде называется `C`. Чтобы не путать
его с кандидатами RPQ, в объяснении eWise-операций используем:

- `D` — выходная матрица GraphBLAS;
- `A`, `B` — её операнды;
- `Mask` — маска;
- `T` — промежуточный результат;
- `C_rpq`, `P_rpq` — кандидаты и накопленные предшественники RPQ.

Исходная RPQ-база перед общим рефакторингом —
[`6e3a9d80`](https://github.com/MikhailSvirukov/LAGraph/blob/6e3a9d8091f5a7e0e15ecabe36c694da7778d286/experimental/algorithm/LAGraph_2RpqPath.c#L1359-L1417).
В ней существенны четыре операции:

| Операция RPQ | Вызов GraphBLAS и особенности |
| --- | --- |
| Первое произведение | `H = transpose(N_a) * M`; пользовательское полукольцо, без маски и accum, REPLACE, AUTO |
| Второе произведение | `C_rpq = predecessor_union(C_rpq, H * A_a)`; пользовательское полукольцо, без маски, пользовательский accum, AUTO |
| Новый фронт | `next_frontier<C_rpq> = has_new(C_rpq, P_rpq)` через eWiseUnion; структурная маска, REPLACE, без accum |
| Накопление | `P_rpq<next_frontier> = merge(C_rpq, P_rpq)` через eWiseUnion; структурная маска, без REPLACE и accum; выход совпадает со вторым операндом |

Сохранение списка матриц и `Seen` во втором эксперименте убирает два последних
сравнения/слияния предшественников, но не отменяет выбор представлений и ядер
в двух произведениях.

## 1. Как маска работает в eWiseUnion

### 1.1. Цепочка вызовов и две стадии применения маски

`GxB_Matrix_eWiseUnion` читает дескриптор, нормализует маску и вызывает
`GB_ewise` с флагами `eWiseAdd=true`, `is_eWiseUnion=true`:
[вход в API](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GxB_Matrix_eWiseUnion.c#L64-L85).

Далее путь имеет вид:

```text
GxB_Matrix_eWiseUnion
  → GB_ewise
    → GB_add
      → GB_add_sparsity: применять ли Mask сейчас и в каком формате строить T
      → phase0: набор векторов и отображения операндов
      → phase1: задачи и подсчёт записей sparse/hyper-результата
      → phase2: заполнение значений
    → либо transplant T в D
    → либо GB_accum_mask: обновление прежнего D через Mask
```

Маска может ограничивать построение `T` либо применяться позднее.
Решение действительно принимается внутри `GB_add_sparsity`, а не только
следует из математической записи `D<Mask>`:
[вызов и передача маски в phase0/phase1](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GB_add.c#L164-L224),
[построение T из GB_ewise](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/ewise/GB_ewise.c#L373-L396).

### 1.2. Точное условие для маленькой sparse/hypersparse-маски

При недополненной sparse/hypersparse-маске и наличии sparse/hyper-операндов
используется следующая логика:

```text
apply_mask = all_easy_mask
          OR 8 * nnz(Mask) < nnz(sparse/hyper A) + nnz(sparse/hyper B)
```

Bitmap/full-операнд в правую часть этой оценки не входит. В комментарии
рядом с вызовом написано `<=`, но **исполняемый макрос использует строго `<`**.
Именно его нужно воспроизводить при проверке эвристики:
[решение](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GB_add_sparsity.c#L106-L155),
[макрос сравнения](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mask/GB_mask_very_sparse.h#L13-L18).

`all_easy_mask` требует структурной маски и алиасинга данных:
либо full `A` и `Mask == B`, либо full `B` и `Mask == A`, либо
`Mask == A == B`. Это не общее правило «маска равна одному из sparse-входов».
Кроме глобального условия есть аналогичная проверка на уровне отдельного
вектора, где вектор может быть плотным даже в sparse-матрице:
[easy-mask в ядре](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/template/GB_add_sparse_M_sparse.c#L54-L92).

Если оба операнда bitmap/full, sparse-маска используется сразу. Если ранняя
маска отвергнута, формат `T` пересчитывается как для операции без маски:
может быть построено полное объединение структур, хотя финально нужны
только немногочисленные позиции.

### 1.3. Что делает ядро, когда маленькую маску используют сразу

Основной `Method14` идёт по записям маски. На каждой разрешённой позиции:

- bitmap/full или полностью заполненный вектор операнда даёт прямой доступ;
- sparse-вектор ищется бинарным поиском;
- если найдены оба операнда, вызывается оператор на обоих значениях;
- если найден только один, eWiseUnion вызывает оператор с подстановкой,
  а eWiseAdd переносит единственное значение.

Это видно непосредственно в
[цикле по маске и поисках A/B](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/template/GB_add_sparse_M_sparse.c#L199-L280).
Поэтому для этого пути основная работа поиска имеет порядок обхода маски
с логарифмическими поисками внутри затронутых sparse-векторов, а не полного
обхода всех записей обоих операндов. Это оценка данного ядра, а не обещание
такой сложности для всего публичного вызова.

Ещё до ядра:

- `GB_add` завершает pending-работу, удаление zombies и сортировку входов,
  когда это необходимо:
  [wait входов](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GB_add.c#L126-L133);
- для hypersparse-маски phase0 строит набор векторов по её hyperlist,
  копирует его и сопоставляет векторы A/B; могут строиться hyper-hash-индексы
  операндов:
  [phase0](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GB_add_phase0.c#L268-L345);
- несовпадение CSR/CSC и дескрипторов может привести к явному транспонированию:
  [подготовка ориентации](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/ewise/GB_ewise.c#L178-L202),
  [создание AT/BT](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/ewise/GB_ewise.c#L261-L282).

Количество непустых позиций маски — не единственная характеристика: для
sparse-структуры есть массив указателей по всем хранимым векторам, для
hypersparse — только hyperlist. На матрице с огромной размерностью это
различие нужно учитывать отдельно от `nnz(Mask)`.

### 1.4. Дополненная и bitmap/full-маски

| Маска и операнды | Раннее применение и результат T |
| --- | --- |
| Нет маски; A/B sparse/hyper | T sparse/hyper |
| Недополненная sparse/hyper; любые A/B | T sparse/hyper, если маска применена; выбор ранней маски описан выше |
| Недополненная bitmap/full; оба A/B sparse/hyper | Маска применяется, T sparse/hyper |
| Недополненная bitmap/full; хотя бы один A/B bitmap/full | Маска применяется, T bitmap |
| Дополненная sparse/hyper; оба A/B sparse/hyper | Маска применяется позднее, сначала строится объединение |
| Дополненная маска; хотя бы один A/B bitmap/full | Обычно T bitmap; отдельные kernels учитывают маску при построении |

Это именно выбор промежуточного представления и метода в
[GB_add_sparsity](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GB_add_sparsity.c#L87-L257).
Маленькая **дополненная** маска не означает маленькую область вычисления:
разрешена почти вся матрица. Bitmap/full-маска также не становится дешёвой
лишь потому, что значений true в ней мало: её представление и размер массива
остаются плотными.

Структурная маска использует присутствие записи; значимая читает её значение.
У structural-пути есть описанные easy-mask-оптимизации. REPLACE определяет
сохранение прежнего результата вне маски, но само по себе не принуждает
раннюю маску: `GB_add_sparsity` вообще не получает REPLACE и accum.
До этого iso-маска встроенного типа может быть нормализована: одинаковое
ненулевое значение превращает её в structural-маску, одинаковый ноль —
в пустую/полную область в зависимости от дополнения. UDT сюда не относится:
[GB_get_mask](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mask/GB_get_mask.h#L24-L55).

### 1.5. Почему маленькая маска не гарантирует дешёвое обновление большой P

После построения `T` `GB_ewise` может перенести его буферы в выход без полного
копирования, если нет accum, ориентации совпадают, маска уже учтена и выход
пуст либо включён REPLACE. Иначе нужен `GB_accum_mask`:
[условие быстрого переноса](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/ewise/GB_ewise.c#L490-L510).

В `GB_accum_mask` существуют ещё два варианта:

- bitmap/full-выход с маской или accum обновляется через subassign;
- sparse/hyper-выход тоже может обновляться через subassign, если
  `nnz(T) + pending(D) <= nnz(D)` и D не имеет алиасинга с маской или T;
- иначе формируется промежуточный Z и выполняется итоговое маскирование;
  завершение pending-работы D само может поменять его формат и переключить
  решение на subassign.

Точные условия находятся в
[выборе метода accum/mask](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mask/GB_accum_mask.c#L283-L353),
а вызовы — в
[subassign и финальном mask](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mask/GB_accum_mask.c#L370-L463).
Таким образом, отсутствие REPLACE не означает обязательного копирования всей
старой P, но и не исключает дорогого завершения её отложенной работы.

### 1.6. Конкретно два вызова RPQ

**Фронт.** Здесь `Mask=A=C_rpq`, `B=P_rpq`, выход — другая BOOL-матрица,
REPLACE включён. Если оба входа sparse/hyper и нет easy-mask-условия,
ранняя маска выбирается при:

```text
8*nnz(C_rpq) < nnz(C_rpq)+nnz(P_rpq)
то есть nnz(P_rpq) > 7*nnz(C_rpq).
```

Это вывод из кода эвристики, а не отдельный специальный случай RPQ.
Если условие не выполнено, callback `has_new` может вызываться и на позициях
объединения, которые потом будут исключены маской. При ранней маске,
совпадающих ориентациях и REPLACE возможен быстрый перенос T в новый фронт.

**Накопление P.** Здесь маска — следующий фронт, A — кандидаты, B и выход — P.
При маленьком фронте ранняя маска часто допустима по той же оценке, но после
построения T нельзя просто заменить всю P этим T: нужно сохранить старые
ячейки вне маски. Поэтому остаётся accum/mask/subassign-стадия. Алиасинг
выхода с B разрешён публичным вызовом; в условии subassign сравниваются D
с уже созданными T и Mask, а не просто с исходным B.

**Потенциальное узкое место:** не «маленькая маска сама медленная», а
бинарные поиски, подготовка большого P, поздняя маска или завершение обновления
P. Чтобы выбрать между ними, нужны отдельные времена и фактический путь
`GB_BURBLE`, а также число вызовов пользовательского оператора.

## 2. Сочетания hypersparse/sparse/bitmap/full

### 2.1. Уровень разреженности и ориентация — разные оси

| Представление | Хранение структуры | Базовая цена памяти для не-iso значений |
| --- | --- | --- |
| hypersparse | p по присутствующим векторам, h с их номерами, i, x | Пропорциональна записям и числу присутствующих векторов |
| sparse | p по всем векторам, i, x | Пропорциональна записям плюс размерности по векторам |
| bitmap | b — **байт**, не один бит, на каждую позицию; x по всем позициям | Примерно `m*n*(1+sizeof(value))` |
| full | Структурные индексы не нужны; x по всем позициям | Примерно `m*n*sizeof(value)` |

CSR/CSC определяет, что считается вектором: строка или столбец. `iso` —
ещё одна независимая характеристика: одинаковое значение хранится один раз,
но структура/bitmap остаётся. Нулевое значение, false и пустой набор внутри UDT
сами по себе не означают отсутствие записи. AUTO-разреженность ориентируется
на структуру ячеек, а не на размер списков по указателям внутри RPQ-значений.

Для bitmap цена полноразмерных буферов видна в
[sparse→bitmap](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_s2b.c#L73-L126).
32/64-битные варианты индексных массивов меняют константы, но не эту разницу
порядков. Создание матрицы и её AUTO-настройки разобраны в
[GB_new](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/matrix/GB_new.c#L105-L139).

### 2.2. eWiseAdd/eWiseUnion: прямые сочетания вместо обязательного выравнивания

Обе операции проходят через `GB_ewise → GB_add`; флаг eWiseUnion меняет
обработку односторонних записей и необходимость alpha/beta. Выбор sparse/
bitmap/full-пути при одинаковых структурах одинаков. Без маски:

| A | B | Первоначальный T |
| --- | --- | --- |
| sparse/hyper | sparse/hyper | sparse; hyper, если оба hyper |
| sparse/hyper | bitmap | bitmap |
| bitmap | bitmap | bitmap |
| любое | full | full |

При наличии недополненной sparse/hyper-маски T может быть sparse независимо
от плотных форматов A/B. При маске hyper, применённой сразу, phase0 берёт
hyperlist результата от маски; без такой маски оба hyper-входа объединяют
свои hyperlist. Это не требует превращать оба входа в sparse или bitmap:
[таблица и выбор](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GB_add_sparsity.c#L44-L155),
[формирование hyperlist](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GB_add_phase0.c#L268-L361).

Для sparse/hyper-результата есть символическая фаза подсчёта и численная
фаза заполнения. Для bitmap/full результат выделяется под весь прямоугольник:
[размер результата в phase2](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GB_add_phase2.c#L268-L307).
Например, bitmap+bitmap без маски проходит по всему массиву позиций, проверяя
байты присутствия и записывая bitmap результата:
[цикл](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/template/GB_add_bitmap_noM_21.c#L19-L55).

Следствие: смешанные форматы поддерживаются напрямую, но переход результата
от sparse к bitmap/full меняет объём выделения и обхода с числа записей на
число всех позиций. В RPQ матрица «мало состояний × очень много вершин» может
иметь большой прямоугольник даже при маленьком числе строк.

eWiseAdd не меняет этот выбор формата и не устраняет поиски структуры.
Его самостоятельный выигрыш — перенос значения без callback на односторонних
позициях. Для разных пользовательских типов этот перенос запрещён проверками
совместимости; общий тип C/P устраняет именно это препятствие:
[проверки доменов](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/ewise/GB_ewise.c#L86-L140).

### 2.3. mxm: формат промежуточного продукта выбирается вместе с методом

Для SAXPY решение принимает `GB_AxB_saxpy_sparsity`. Ниже нормализованное
внутреннее произведение `A*B`; H=hyper, S=sparse, Bm=bitmap, F=full:

| Условия без недополненной sparse/hyper-маски | Представление и метод |
| --- | --- |
| Правый операнд H | Результат H, saxpy3 |
| A=H/S, правый S | Результат S, saxpy3 |
| A=Bm/F, правый S | S, если число непустых векторов правого `< n/4`; иначе Bm |
| A=H/S, правый Bm/F | S, если `nnz_held(A) < m/20`; иначе Bm |
| Оба Bm/F | Bm, кроме специальных iso/full-случаев |
| Недополненная sparse/hyper-маска | saxpy3; результат H, если правый H, иначе S |

Это буквальные условия в
[GB_AxB_saxpy_sparsity](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy_sparsity.c#L38-L78)
и
[ветвлении по форматам](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy_sparsity.c#L173-L240).
`m=A->vlen`, `n=B->vdim` во внутренней ориентации; это не универсальные
пороги плотности результата и не те же параметры, что bitmap_switch.

Внутри SAXPY sparse/hyper-продукт идёт в saxpy3. Если нужен bitmap и A
bitmap/full, а B sparse/hyper, вызывается dot2 без явного транспонирования
A; в остальных bitmap-случаях — saxbit. То есть даже сообщение верхнего
уровня «saxpy» не всегда означает одно и то же численное ядро:
[окончательное разветвление](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy.c#L202-L266).

Кроме этого существуют in-place saxpy4/saxpy5 для full-выхода при подходящем
accum и типах:
[специальные пути](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy.c#L105-L149).
Обычный sparse RPQ-продукт не получает такой путь только из-за наличия accum.

## 3. Когда и насколько полностью перестраивается матрица

### 3.1. Формат контролируется в точках conform, а не фоновым наблюдателем

`GB_conform` учитывает разрешённые форматы (`sparsity_control`), текущее
представление, заполненность и число непустых векторов. При AUTO, если
матрица структурно полная, выбирается full; иначе — hyper/sparse/bitmap:
[основной диспетчер](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_conform.c#L118-L150),
[AUTO-ветка](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_conform.c#L363-L380).
Принудительный FULL с неполной структурой может приводить к bitmap, поскольку
отсутствующие позиции всё ещё нужно представлять:
[случай FULL](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_conform.c#L228-L244).

Conform вызывается при завершении вычисления/переносе T в выход и при
сборке отложенных изменений. Поэтому преобразование может входить во время
eWise/mxm либо проявиться в последующем wait/nvals, если там завершается
pending-работа. Нельзя считать, что достижение порога немедленно запускает
отдельное фоновое перестроение.

Важно отличать гистерезис существующей матрицы от создания нового T внутри
каждой операции. Ядро может снова построить T в bitmap, а настройки выхода
затем потребуют sparse. Гистерезис конечного объекта не исключает такого
повторного временного построения и преобразования. Аналогично, новые H/C
каждой итерации начинают собственную историю форматов; монотонный рост P
сам по себе ещё не означает стабильности форматов всех промежуточных матриц.
Разделение выбора T и финального conform видно в указанных выше
GB_add_sparsity/GB_ewise и
[завершении mxm](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_mxm.c#L176-L215).

### 3.2. Точные пороги sparse/hyper ↔ bitmap

Для параметра `b = A->bitmap_switch`:

```text
sparse/hyper → bitmap: nnz > b * (vlen*vdim), с проверкой допустимого размера
bitmap → sparse:       nnz <= (b/2) * (vlen*vdim)
```

Это гистерезис: в диапазоне `(b/2, b]` существующее представление сохраняется.
Проверки используют float-преобразование счётчиков, поэтому на самых больших
размерах граница определяется вычислением в коде, а не точной рациональной
арифметикой:
[переход в bitmap](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_sparse_to_bitmap_test.c#L23-L38),
[возврат в sparse](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_bitmap_to_sparse_test.c#L28-L44).

Начальное `b` зависит от `min(nrows,ncols)`, не от размера значения UDT:

| Минимальная размерность | b |
| --- | --- |
| ≤1 | 0.04 |
| 2 | 0.05 |
| 3–4 | 0.06 |
| 5–8 | 0.08 |
| 9–16 | 0.10 |
| 17–32 | 0.20 |
| 33–64 | 0.30 |
| >64 | 0.40 |

[Константы](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/global/GB_Global.c#L187-L207),
[выбор по размерности](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/global/GB_Global.c#L520-L530),
[установка в новой матрице](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/matrix/GB_new.c#L109-L134).
У матриц с малым числом состояний bitmap может появиться при существенно
меньшей структурной плотности, чем у больших квадратных графовых матриц.
Изменение размера структуры значения общего типа само по себе не изменяет b,
но меняет цену полноразмерного массива x.

### 3.3. Точные пороги sparse ↔ hypersparse

Здесь учитывается не число записей, а число непустых хранимых векторов `k`
из `n=vdim`. Для `h=hyper_switch`:

```text
sparse → hyper: n>1 и k <= n*h
hyper → sparse: n<=1 или k > 2*n*h
```

По умолчанию h=0.0625. Между 6.25% и 12.5% непустых векторов действует
гистерезис. CSR/CSC меняет смысл вектора и, следовательно, может менять
решение при одной и той же математической матрице:
[значение h по умолчанию](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/include/GB_defaults.h#L17-L23),
[sparse→hyper](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_sparse_to_hyper_test.c#L18-L33),
[hyper→sparse](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_hyper_to_sparse_test.c#L18-L33).

### 3.4. Что реально выделяется и копируется

| Переход | Работа по коду |
| --- | --- |
| sparse→hyper | Сканирование старых указателей p по всем векторам, создание нового p и h; i и x остаются на месте |
| hyper→sparse | Обычно новый p длины `vdim+1`, заполнение по hyperlist, удаление h и hyper-hash; i и x сохраняются. Есть быстрые случаи одного вектора/полного hyperlist |
| sparse/hyper→bitmap | Новый bitmap на все позиции; обычно новый полноразмерный x, обнуление и scatter существующих значений. Старые буферы освобождаются после подготовки новых |
| bitmap→sparse | Новые p/i и, для не-iso, x под присутствующие записи; обход bitmap, сборка компактных массивов и замена старых буферов |
| структурно полная матрица→full | Удаляются p/h/i/b, имеющийся x сохраняется; полного копирования значений не требуется при допустимых условиях |
| full→bitmap | Выделяется bitmap и заполняется единицами; массив значений сохраняется |

Источники по порядку:
[sparse→hyper](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_sparse_to_hyper.c#L65-L176),
[hyper→sparse](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_hyper_to_sparse.c#L65-L119),
[sparse→bitmap](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_s2b.c#L73-L158),
[bitmap→sparse](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_bitmap_to_sparse.c#L47-L126),
[any→full](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_any_to_full.c#L27-L61),
[full→bitmap](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/convert/GB_convert_full_to_bitmap.c#L34-L61).

Исключение для sparse→bitmap: если матрица iso либо as-if-full, существующий
x может переиспользоваться. Поэтому утверждение «любой переход формата
копирует все значения» неверно. Даже в обычном случае копируются **значения
GraphBLAS**, то есть структуры-ручки RPQ с указателями; GraphBLAS не копирует
содержимое внешних списков предшественников по этим указателям.

Пиковая память может включать одновременно старые и новые массивы.
При маленьком nnz и огромном прямоугольнике цена calloc нового bitmap-x
может оказаться важнее собственно численных callbacks. Это потенциальный
эффект; его наличие в конкретном прогоне требует измерения форматов и памяти.

### 3.5. Материализация и nvals не эквивалентны

`GrB_Matrix_nvals` собирает pending tuples, но допускает zombies и jumbled;
число возвращается как `nnz - nzombies`:
[GB_nvals](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/nvals/GB_nvals.c#L28-L44).
Значит, nvals может быть точкой существенной работы, но не гарантирует
полной сортировки и создания всех вспомогательных структур.

`GrB_Matrix_wait` при необходимости вызывает GB_wait и строит hyper-hash;
в GB_wait bitmap/full возвращаются быстро, а sparse/hyper могут проходить
сборку pending, удаление zombies, unjumble и conform:
[публичный wait](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/wait/GrB_Matrix_wait.c#L30-L39),
[bitmap/full quick return](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/wait/GB_wait.c#L81-L103),
[unjumble/conform](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/wait/GB_wait.c#L289-L310),
[перенос собранного результата с conform](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/wait/GB_wait.c#L447-L452).
В профиле нужно различать время вызова операции, последующий nvals/wait
и затраты диагностического снимка, который сам способен материализовать вход.

## 4. Как AUTO выбирает mxm

### 4.1. Полная цепочка решения

```text
GrB_mxm: чтение GxB_AxB_METHOD из дескриптора
  → GB_mxm: проверки и pending-работа
    → GB_AxB_meta:
        нормализация CSR/CSC и transpose
        выбор swap_rule и flipxy
        выбор row/column scaling либо DOT/SAXPY
      → DOT: dot4 / dot3 / dot2
      → SAXPY: special in-place / saxpy3 / bitmap-путь
        → задачи fine/coarse, Hash/Gustavson
        → factory / JIT / generic
    → transplant/conform либо accum_mask
```

[Публичный вызов и дескриптор](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GrB_mxm.c#L42-L63),
[вход в meta](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_mxm.c#L108-L154),
[завершение результата](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_mxm.c#L172-L215).

AUTO выбирает путь по текущим структурам и эвристикам. Здесь нет обучения
на прошлых RPQ-запросах или пробного выполнения всех вариантов с таймером.

### 4.2. Сначала CSR/CSC и выбор, какую сторону транспонировать

CSR-матрица интерпретируется как транспонированная CSC; дескрипторы
соответственно инвертируются. Затем может использоваться тождество
`(A*B)' = B'*A'`: меняются порядок операндов, транспонирование результата
и `flipxy`, чтобы сохранить исходную семантику пользовательского умножения:
[нормализация](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_meta.c#L208-L242),
[применение swap_rule](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_meta.c#L424-L450).

Цена транспонирования A/B оценивается через `nnz_held`, а цена возможного
результата C — консервативно через размер полного прямоугольника. В нескольких
случаях сравниваются `A_work` и `B_work+C_work` либо наоборот; для формы
`A'*B` сначала предварительно оценивается, будет ли выбран DOT или SAXPY:
[оценки работы](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_meta.c#L129-L138),
[правила swap](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_meta.c#L302-L400).
Следовательно, один логический флаг transpose не означает обязательного
физического транспонирования этого же операнда.

### 4.3. Нормализованная форма A′*B

`GB_AxB_meta_adotb_control` начинает с SAXPY. При AUTO выбирает DOT, если
подходит хотя бы один из трёх вариантов:

1. **dot4:** in-place накопление в full-результат, без маски, accum совпадает
   с операцией сложения полукольца, выход не iso и типы согласованы.
2. **dot3:** недополненная sparse/hypersparse-маска — вычислять dot product
   только в указанных маской позициях.
3. **dot2:** вычисление bitmap-результата по дополнительной эвристике.

[Порядок выбора](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_meta_adotb_control.c#L60-L87),
[условия dot4/dot3](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_mxm.h#L217-L250).

Для dot2:

- если A или B bitmap/full — выбирается DOT;
- иначе оба sparse/hyper: `c = nonempty_vectors(A)*nonempty_vectors(B)`;
- если `c > nnz(A)+nnz(B)`, выбирается SAXPY;
- иначе если `nnz(A)+nnz(B) > 10000*c` либо `c <= 100`, выбирается DOT;
- иначе DOT выбирается при `row_degree(A) < 0.125` и
  `col_degree(A) > 1200`; в остальных случаях SAXPY.

Порядок условий важен: например, правило `c <= 100` не обходится раньше
проверки слишком большого результата. `c` оценивается через непустые векторы,
а не обязательно через полные математические размеры результата:
[вся dot2-эвристика](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_dot2_control.c#L23-L83).

При выборе SAXPY для `A'*B` создаётся явная AT; DOT использует исходные
колонки без такого транспонирования:
[подготовка AT и вызовы](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_meta.c#L599-L655).

### 4.4. Нормализованные A*B′ и A*B

Для `A*B'` после исключения диагонального scaling DOT выбирается только
явным пользовательским `GxB_AxB_DOT`; AUTO остаётся на SAXPY, с подготовкой
транспонированного B:
[эта ветка](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_meta.c#L660-L700).

Для `A*B`:

- явный DOT принуждает DOT;
- явные SAXPY/HASH/GUSTAVSON направляют в SAXPY-семейство;
- при AUTO для hyper A и bitmap/full B сначала оценивается saxpy-формат:
  если он bitmap, остаётся SAXPY; если sparse, выбирается DOT;
- для недополненной sparse/hyper-маски и двух bitmap/full-входов — DOT;
- в остальных случаях — SAXPY.

[Точные условия](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_meta.c#L754-L817).
Чтобы выполнить DOT для этой формы, meta может создать AT. Поэтому
принудительный DOT может добавить транспонирование, которого не было бы
при SAXPY; сравнивать нужно полную операцию, а не только численное ядро.

Диагональные row/column scaling проверяются отдельно. Пользовательские
индексные бинарные операторы RPQ не допускают этих scaling-путей в этом
коммите:
[allow_scale](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_meta.c#L111-L126).

### 4.5. Hash и Gustavson — выбор аккумулятора внутри saxpy3

Нельзя интерпретировать SAXPY, HASH и GUSTAVSON как три полностью независимых
семейства умножения. Для sparse/hyper-продукта saxpy3 делит работу на
coarse/fine-задачи и выбирает аккумулятор на задачу: плотный Gustavson
или компактную хеш-таблицу.

В `GB_hash_table_nitems` для `cvlen` — длины выходного вектора и `flmax` —
оценки максимальной работы одного вычисляемого вектора:

```text
если явно GUSTAVSON либо flmax >= cvlen/2:
    размер аккумулятора = cvlen
иначе:
    hsize = 2 << (floor_log2(flmax)+1)
    если явно HASH:
        перейти к Gustavson при hsize >= cvlen
    иначе AUTO/SAXPY:
        перейти к Gustavson при hsize >= cvlen/12
```

Это точная проверяемая формула; комментарий в начале saxpy3 упоминает
порог `m/16`, но **реальный код выбора использует `cvlen/12`**:
[исполняемые условия](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy3_slice_balanced.c#L56-L106).
Даже явно выбранный HASH поэтому не гарантирует хеш-аккумулятор для всех задач.

Есть быстрый однопоточный случай: без маски, без явно выбранного HASH,
при `min(nnz(A),nnz(B)) > cvlen/16` анализ flops вообще пропускается и
создаётся одна coarse Gustavson-задача:
[quick path](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy3.c#L264-L288).
В остальных случаях оплачиваются анализ flops, нарезка задач и workspace.

Маска влияет и на этот уровень. Saxpy3 оценивает `Mwork` и работу продукта;
слишком дорогую sparse-маску может отбросить и заново выполнить анализ без
неё, оставив применение на финальную стадию. Для bitmap/full-маски выбирает
между прямым обращением к маске и scatter в Gustavson workspace:
[оценки и bitmap/full](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy3_slice_balanced.c#L298-L388),
[отказ от дорогой маски](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy3_slice_balanced.c#L392-L405),
[повторный вызов без маски](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy.c#L222-L234).
В текущих двух RPQ-произведениях масок нет, но эти условия важны для возможных
дальнейших экспериментов с маскированным mxm.

### 4.6. Выбранный алгоритм и JIT — разные решения

После выбора структуры и задач идут попытки factory-ядра, JIT/PreJIT,
затем generic, если предыдущая стадия вернула `GrB_NO_VALUE`:
[численная стадия saxpy3](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy3.c#L608-L666),
[аналогично для eWise](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/add/GB_add_phase2.c#L458-L497).

Если полукольцо не JIT-able, его специальный hash запрещает кодирование
JIT-задачи:
[проверка semiring hash](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/jitifyer/GB_encodify_mxm.c#L42-L51).
Для пользовательских индексных умножителей есть отдельные generic-ветви
с корректным flipxy:
[generic indexed multiply](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/mxm/GB_AxB_saxpy_generic.c#L204-L256).

В исходной RPQ-базе тела пользовательских операций не передаются как
JIT-определения; определения UDT помогают внутренним copy/select/conversion
ядрам, но сами по себе не превращают полукольцо в специализированный JIT-mxm.
У пользовательского оператора для JIT нужны и имя, и текст определения:
[формирование hash оператора](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/op/GB_op_name_and_defn.c#L89-L96).
Поэтому фраза «JIT включён» не отвечает ни на вопрос DOT/SAXPY, ни на вопрос,
какая часть вызова фактически скомпилирована. Это нужно фиксировать отдельно.

### 4.7. Что можно сказать именно о двух RPQ-произведениях

Если все входы и выход CSC, первое `N_a' * M` естественно попадает в ветку
`A'*B`: без маски и accum dot3/dot4 не подходят; остаётся эвристика dot2
либо SAXPY с транспонированием N. Второе `H*A_a` при sparse/hyper-входах
и без маски обычно попадает в SAXPY, затем Hash/Gustavson.

Но это **условный разбор**, не установленный путь конкретного запуска.
По умолчанию GraphBLAS создаёт CSR-матрицы, вызывающий код может менять
ориентацию, а RPQ использует матрицы входных графов как есть:
[default BY_ROW](https://github.com/DrTimothyAldenDavis/GraphBLAS/blob/be04a0e42b4f074fac159ead9d5840880b2704cd/Source/global/GB_Global.c#L198-L209),
[получение входов RPQ](https://github.com/MikhailSvirukov/LAGraph/blob/6e3a9d8091f5a7e0e15ecabe36c694da7778d286/experimental/algorithm/LAGraph_2RpqPath.c#L876-L898).
После нормализации CSR/CSC и swap_rule логическое первое/второе произведение
может соответствовать другой внутренней форме.

Кроме того, второе произведение накопляет текущие кандидаты через accum.
Время публичного mxm включает не только сам продукт T, но и объединение
с уже накопленной C_rpq через `GB_accum_mask`, а также возможный conform.
Без разделения этих стадий нельзя приписать всё время второго mxm неудачному
выбору численного ядра.

## 5. Как проверить узкие места на наших запросах

Исследование выявляет допустимые причины расходов, но не ранжирует их без
измерений. Для каждого вызова стоит сопоставить:

| Гипотеза | Что наблюдать |
| --- | --- |
| Маска применяется поздно | `GB_BURBLE` с `mask later`; соотношение `8*nnz(Mask)` и sparse-входов; число callbacks вне ожидаемых позиций |
| Ранняя маска дорогая из-за поисков | nnz маски, длины затронутых векторов, sparse/hyper-формат, время символической/численной фазы; наличие hyper-hash подготовки |
| Накопление в большой P дорого после построения T | Отдельные времена eWiseUnion и wait, путь `via assign`/`via add`, pending, формат P до/после |
| Результат переходит в bitmap | Формат и фактические bytes до/после, размер прямоугольника и значения UDT, bitmap_switch, пик памяти |
| Переход hyper↔sparse дорогой | Число непустых векторов, vdim, CSR/CSC; сообщения преобразования и размер p/h |
| AUTO выбирает дорогую транспозицию | BURBLE о transpose/swap, форматы и размеры обоих входов, фактическое семейство и вариант ядра |
| Анализ/аккумуляторы дороже умножения | Число задач/потоков, coarse/fine Hash/Gustavson, flops-анализ, workspace и распределение работы по векторам |
| Второй mxm тратится на accum | Отдельно продукт и накопление, размер кандидатов до метки/после метки, число вызовов predecessor_union и скопированных записей |

Встроенный `GxB_BURBLE` уже выводит выбор многих путей: `GB_add` печатает
форматы и `mask later`, `GB_AxB_meta` — DOT/SAXPY и транспонирования,
saxpy3 — виды задач. Эти сообщения находятся в тех же местах исходников,
на которые даны ссылки выше. BURBLE и расширенные снимки сами создают
расходы, поэтому их использовать для диагностики, а основные сравнительные
времена подтверждать на обычных ветках без подробного профилирования.

Сравнения eWiseUnion/eWiseAdd проводить при одном типе и управлении памятью,
одном GraphBLAS-коммите, сопоставимых форматах, числе потоков и состоянии
JIT-кэша. Вариант с набором C меняет число раскрытий конфигураций, состав
фронтов и время второй фазы, поэтому он является сравнением алгоритмов,
а не только двух реализаций одного eWise-вызова.

## Ограничения этого разбора

- Подробно рассмотрен CPU-путь. В сборке с CUDA до CPU-диспетчеризации
  существуют дополнительные ветви; их нельзя переносить на обычную CPU-сборку.
- Таблицы описывают выбор промежуточного результата, а не обещание финального
  формата после conform и не полный перечень всех iso/empty/aliasing-оптимизаций.
- Не изменены исходники GraphBLAS и не предложен принудительный режим в
  качестве доказанного ускорения. Для выбора настройки необходимы указанные
  наблюдения на реальных RPQ-запросах.
- Источником порогов служит исполняемый код данного SHA. Два обнаруженных
  расхождения с комментариями (`<` против `<=` и `/12` против `/16`) отмечены
  явно, чтобы описание не воспроизводило устаревшие подсказки как правила.
