import OMAReductions.R_OeisA109074_conjecture_R1

/-! # Row enumeration for OEIS A109074
Credit: @shivareddy42. Correctness of the recursive counter on arbitrary lists of rows. -/

namespace OMA.A109074Counting

open OeisA109074

/-- All ordered choices of exactly k rows from the given list. -/
def rowChoices {α : Type*} (rows : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k+1 => rows.flatMap fun r => (rowChoices rows k).map (List.cons r)

theorem mem_rowChoices {α : Type*} {rows : List α} {xs : List α} {k : ℕ} :
    xs ∈ rowChoices rows k ↔ xs.length = k ∧ ∀ r ∈ xs, r ∈ rows := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [rowChoices]
  | succ k ih =>
    cases xs with
    | nil => simp [rowChoices]
    | cons x xs => simp [rowChoices, ih, and_comm, and_left_comm, and_assoc]

theorem nodup_rowChoices {α : Type*} {rows : List α} (hr : rows.Nodup) (k : ℕ) :
    (rowChoices rows k).Nodup := by
  induction k with
  | zero => simp [rowChoices]
  | succ k ih =>
    refine List.nodup_flatMap.mpr ⟨fun r _ => ih.map List.cons_injective, ?_⟩
    refine hr.imp fun {r s} hrs => ?_
    intro xs hx hy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hy
    exact hrs (List.cons.inj hu).1.symm

/-- Starting from the supplied column sums, each new prefix has entries 0 or 1,
and the completed columns sum to 1. -/
def accepts (sums : List ℤ) : List (List ℤ) → Bool
  | [] => sums.all (· == 1)
  | r :: rs =>
    let next := List.zipWith (· + ·) sums r
    next.all (fun s => s == 0 || s == 1) && accepts next rs

private theorem foldCount {α : Type*} (rows : List α) (w : α → ℕ) (start : ℕ) :
    rows.foldl (fun a r => a + w r) start = start + (rows.map w).sum := by
  induction rows generalizing start with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem count_eq_filter (rows : List (List ℤ)) (k : ℕ) (sums : List ℤ) :
    countVsasmRows rows k sums = ((rowChoices rows k).filter (accepts sums)).length := by
  induction k generalizing sums with
  | zero =>
    cases h : sums.all (· == 1) <;> simp [countVsasmRows, rowChoices, accepts, h]
  | succ k ih =>
    let next (r : List ℤ) := List.zipWith (· + ·) sums r
    let ok (r : List ℤ) := (next r).all (fun s => s == 0 || s == 1)
    change rows.foldl (fun a r => if ok r then a + countVsasmRows rows k (next r) else a) 0 = _
    have addScore (a : ℕ) (r : List ℤ) :
        (if ok r then a + countVsasmRows rows k (next r) else a) =
          a + (if ok r then countVsasmRows rows k (next r) else 0) := by split <;> simp
    simp_rw [addScore]
    rw [foldCount, Nat.zero_add, rowChoices, List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [List.filter_map, List.length_map]
    change (if ok r then countVsasmRows rows k (next r) else 0) =
      ((rowChoices rows k).filter (fun rs => ok r && accepts (next r) rs)).length
    cases ok r <;> simp [ih]

private theorem nodup_trinary (n : ℕ) : (trinaryLists n).Nodup := by
  induction n with
  | zero => simp [trinaryLists]
  | succ n ih =>
    refine List.nodup_flatMap.mpr ⟨fun a _ => by simp, ?_⟩
    refine ih.imp fun {a b} hab t hta htb => ?_
    have tail_of_mem (u l : List ℤ) (h : u ∈ [-1 :: l, 0 :: l, 1 :: l]) : u.tail = l := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> rfl
    exact hab ((tail_of_mem _ _ hta).symm.trans (tail_of_mem _ _ htb))


private def buildRow (h : List ℤ) (m : ℤ) := h ++ [m] ++ h.reverse

private theorem buildRow_inj {h g : List ℤ} {m v : ℤ} (he : buildRow h m = buildRow g v) :
    h = g ∧ m = v := by
  have hl := congrArg List.length he
  simp [buildRow] at hl
  have heq : h.length = g.length := by omega
  have proj (a : List ℤ) (x : ℤ) : (buildRow a x).take a.length = a := by
    simp [buildRow, List.append_assoc]
  have hhalf : h = g := calc
    h = (buildRow h m).take h.length := (proj h m).symm
    _ = (buildRow g v).take g.length := by rw [he, heq]
    _ = g := proj g v
  subst g
  exact ⟨rfl, by simpa [buildRow, List.append_assoc] using he⟩

private def rowOption (h : List ℤ) (m : ℤ) : Option (List ℤ) :=
  if isAsmLine (buildRow h m) then some (buildRow h m) else none

private theorem rowOption_mem {r h : List ℤ} {m : ℤ} (hm : r ∈ rowOption h m) :
    r = buildRow h m := by
  unfold rowOption at hm
  split at hm <;> simp_all

theorem nodup_symAsmRows (n : ℕ) : (symAsmRows n).Nodup := by
  let mid : List ℤ := [-1,0,1]
  change ((trinaryLists n).flatMap fun h => mid.filterMap (rowOption h)).Nodup
  refine List.nodup_flatMap.mpr ⟨fun h _ => ?_, ?_⟩
  · apply List.Nodup.filterMap _ (by decide : mid.Nodup)
    intro a b r ha hb
    exact (buildRow_inj ((rowOption_mem ha).symm.trans (rowOption_mem hb))).2
  · refine (nodup_trinary n).imp fun {h g} hne r hr gr => ?_
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hr
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp gr
    exact hne (buildRow_inj ((rowOption_mem hi).symm.trans (rowOption_mem hj))).1

/-- The recursive counter is the number of distinct accepted row sequences. -/
theorem b_eq_card (n : ℕ) :
    b n = (((rowChoices (symAsmRows n) (2*n+1)).filter
      (accepts (List.replicate (2*n+1) 0))).toFinset).card := by
  rw [List.toFinset_card_of_nodup ((nodup_rowChoices (nodup_symAsmRows n) _).filter _)]
  exact count_eq_filter _ _ _

private def ternary (x : ℤ) := x = -1 ∨ x = 0 ∨ x = 1

private theorem mem_trinary {xs : List ℤ} {n : ℕ} :
    xs ∈ trinaryLists n ↔ xs.length = n ∧ ∀ x ∈ xs, ternary x := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [trinaryLists]
  | succ n ih =>
    cases xs with
    | nil => simp [trinaryLists]
    | cons x xs =>
      simp [trinaryLists, ih, ternary, List.cons.injEq]; aesop

private theorem row_iff (r : List ℤ) (n : ℕ) :
    r ∈ symAsmRows n ↔ r.length = 2*n+1 ∧ (∀ x ∈ r, ternary x) ∧
      r.reverse = r ∧ isAsmLine r = true := by
  let mid : List ℤ := [-1,0,1]
  change r ∈ ((trinaryLists n).flatMap fun h => mid.filterMap (rowOption h)) ↔ _
  constructor
  · intro h
    obtain ⟨u,hu,m,hm,e⟩ := (by simpa only [List.mem_flatMap, List.mem_filterMap] using h :
      ∃ u ∈ trinaryLists n, ∃ m ∈ mid, rowOption u m = some r)
    have he := rowOption_mem (show r ∈ rowOption u m from e)
    subst r
    have hh := mem_trinary.mp hu
    have hmid : ternary m := by simpa [mid, ternary] using hm
    have ok : isAsmLine (buildRow u m) = true := by
      by_contra! hn
      simp [rowOption, hn] at e
    refine ⟨by simp [buildRow, hh.1]; omega, ?_, by simp [buildRow, List.append_assoc], ok⟩
    intro x hx
    simp only [buildRow, List.mem_append, List.mem_singleton, List.mem_reverse] at hx
    rcases hx with (hx | rfl) | hx
    · exact hh.2 _ hx
    · exact hmid
    · exact hh.2 _ hx
  · rintro ⟨hlen, ht, hrev, hok⟩
    have hlt : n < r.length := by omega
    let u := r.take n
    let m := r[n]
    have hu : u ∈ trinaryLists n := mem_trinary.mpr
      ⟨by simp [u, min_eq_left hlt.le], fun x hx => ht _ (List.mem_of_mem_take hx)⟩
    have hm : m ∈ mid := by simpa [mid, ternary] using ht m (List.getElem_mem hlt)
    have tailEq : u.reverse = r.drop (n+1) := by
      rw [show u = r.take n from rfl, List.reverse_take, hrev, show r.length-n=n+1 by omega]
    have he : buildRow u m = r := by
      simp only [buildRow, List.append_assoc, List.singleton_append, tailEq]
      change r.take n ++ r[n] :: r.drop (n+1) = r
      rw [List.getElem_cons_drop, List.take_append_drop]
    exact List.mem_flatMap.mpr ⟨u, hu, List.mem_filterMap.mpr ⟨m, hm, by simp [rowOption, he, hok]⟩⟩

private theorem zipRows {m : ℕ} (a b : Fin m → ℤ) :
    List.zipWith (· + ·) (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => a i + b i) := by
  apply List.ext_getElem <;> simp

/-- Validate columns either one at a time or by updating all prefix sums at once. -/
private theorem accepts_iff_columns {m k : ℕ} (a : Fin k → Fin m → ℤ) (c : Fin m → ℤ) :
    accepts (List.ofFn c) (List.ofFn fun i => List.ofFn (a i)) = true ↔
      ∀ j, isAsmLineAux (c j) (List.ofFn fun i => a i j) = true := by
  induction k generalizing c with
  | zero => simp [accepts, isAsmLineAux, List.all_eq_true]
  | succ k ih =>
    rw [List.ofFn_succ (f := fun i => List.ofFn (a i))]
    simp only [accepts, zipRows, Bool.and_eq_true, ih, List.all_eq_true, List.mem_ofFn]
    simp only [forall_exists_index]
    simp only [List.ofFn_succ (f := fun i => a i _), isAsmLineAux, Bool.and_eq_true]
    aesop

private def partialSum {m : ℕ} (a : Fin m → ℤ) (k : ℕ) :=
  ∑ j : Fin m, if j.val < k then a j else 0

private theorem prefix_succ {m : ℕ} (a : Fin (m+1) → ℤ) (k : ℕ) :
    partialSum a (k+1) = a 0 + partialSum (fun i => a i.succ) k := by
  simp [partialSum, Fin.sum_univ_succ]

private theorem checkLine {m : ℕ} (a : Fin m → ℤ) (c : ℤ) :
    isAsmLineAux c (List.ofFn a) = true ↔ c + partialSum a m = 1 ∧
      ∀ k, 0 < k → k ≤ m → c + partialSum a k = 0 ∨ c + partialSum a k = 1 := by
  induction m generalizing c with
  | zero => simp [partialSum, isAsmLineAux]; omega
  | succ m ih =>
    simp only [List.ofFn_succ, isAsmLineAux, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, ih, prefix_succ, ← add_assoc]
    constructor
    · rintro ⟨hfirst, hlast, hrest⟩
      refine ⟨hlast, ?_⟩
      intro k hk hkm
      cases k with
      | zero => omega
      | succ t =>
        rw [prefix_succ, ← add_assoc]
        cases t with
        | zero => simpa [partialSum] using hfirst
        | succ t => exact hrest (t+1) (by omega) (by omega)
    · rintro ⟨hlast, hrest⟩
      refine ⟨?_, hlast, ?_⟩
      · simpa [prefix_succ, partialSum] using hrest 1 (by omega) (by omega)
      · intro k hk hkm
        simpa only [prefix_succ, ← add_assoc] using hrest (k+1) (by omega) (by omega)

private def lineValid {m : ℕ} (a : Fin m → ℤ) :=
  partialSum a m = 1 ∧ ∀ k : Fin (m+1), partialSum a k.val = 0 ∨ partialSum a k.val = 1

private theorem isAsmLine_iff {m : ℕ} (a : Fin m → ℤ) :
    isAsmLine (List.ofFn a) = true ↔ lineValid a := by
  rw [isAsmLine, checkLine]
  simp only [zero_add, lineValid, and_congr_right_iff]
  intro _
  constructor
  · intro h k
    by_cases hk : k.val = 0
    · simp [hk, partialSum]
    exact h _ (by omega) (by omega)
  · intro h k _ hk
    exact h ⟨k, by omega⟩

private def val (x : Fin 3) : ℤ := (x.val : ℤ) - 1

private theorem val_inj : Function.Injective val := by
  intro x y h
  apply Fin.ext
  unfold val at h
  omega

private def rowList {m : ℕ} (v : Fin m → Fin 3) := List.ofFn (fun j => val (v j))

private def matrixList {m : ℕ} (M : Fin m → Fin m → Fin 3) :=
  List.ofFn (fun i => rowList (M i))

private theorem matrixList_inj {m : ℕ} : Function.Injective (@matrixList m) := by
  intro M N h
  have hout := List.ofFn_injective h
  funext i j
  exact val_inj (congrFun (List.ofFn_injective (congrFun hout i)) j)

private theorem row_reverse {m : ℕ} (v : Fin m → Fin 3) :
    (rowList v).reverse = rowList (fun i => v i.rev) := by
  apply List.ext_getElem
  · simp [rowList]
  · intro i hi hi'
    simp only [rowList, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 2
    apply Fin.ext
    simp
    omega

private theorem rowList_mem (n : ℕ) (v : Fin (2*n+1) → Fin 3) :
    rowList v ∈ symAsmRows n ↔ lineValid (fun j => val (v j)) ∧ ∀ j, v j = v j.rev := by
  rw [row_iff, row_reverse]
  have ht : ∀ x ∈ rowList v, ternary x := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    generalize v j = z
    fin_cases z <;> norm_num [ternary, val]
  simp only [rowList, List.length_ofFn, true_and, isAsmLine_iff, List.ofFn_inj]
  constructor
  · rintro ⟨_, hs, hl⟩
    exact ⟨hl, fun j => val_inj (congrFun hs j).symm⟩
  · rintro ⟨hl, hs⟩
    exact ⟨ht, funext fun j => congrArg val (hs j).symm, hl⟩

private def acceptedRows (n : ℕ) := ((rowChoices (symAsmRows n) (2*n+1)).filter
  (accepts (List.replicate (2*n+1) 0))).toFinset

private def validMatrices (n : ℕ) : Set (Fin (2*n+1) → Fin (2*n+1) → Fin 3) :=
  {M | (∀ i, lineValid (fun j => val (M i j))) ∧
       (∀ j, lineValid (fun i => val (M i j))) ∧ ∀ i j, M i j = M i j.rev}

private theorem matrixList_mem (n : ℕ) (M : Fin (2*n+1) → Fin (2*n+1) → Fin 3) :
    matrixList M ∈ acceptedRows n ↔ M ∈ validMatrices n := by
  have cols := accepts_iff_columns (fun i j => val (M i j)) (fun _ => 0)
  rw [List.ofFn_const] at cols
  change (accepts _ (matrixList M) = true ↔ ∀ j, isAsmLine (List.ofFn fun i => val (M i j)) = true) at cols
  simp only [acceptedRows, List.mem_toFinset, List.mem_filter, mem_rowChoices, cols,
    isAsmLine_iff, validMatrices, Set.mem_ofPred_eq]
  have choices : (∀ r ∈ matrixList M, r ∈ symAsmRows n) ↔
      ∀ i, lineValid (fun j => val (M i j)) ∧ ∀ j, M i j = M i j.rev := by
    change (∀ r ∈ List.ofFn (fun i => rowList (M i)), r ∈ symAsmRows n) ↔ _
    rw [List.forall_mem_ofFn_iff]
    exact forall_congr' fun i => rowList_mem n (M i)
  rw [choices]
  have hl : (matrixList M).length = 2*n+1 := List.length_ofFn
  rw [and_iff_right hl]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨fun i => (hr i).1, hc, fun i => (hr i).2⟩
  · rintro ⟨hr, hc, hs⟩
    exact ⟨fun i => ⟨hr i, hs i⟩, hc⟩

private theorem exists_rowList {r : List ℤ} {m : ℕ} (hlen : r.length = m)
    (ht : ∀ x ∈ r, ternary x) : ∃ v : Fin m → Fin 3, rowList v = r := by
  subst m
  have pick (i : Fin r.length) : ∃ z : Fin 3, val z = r[i.val] := by
    rcases ht _ (List.getElem_mem i.isLt) with he | he | he
    · exact ⟨0, he.symm⟩
    · exact ⟨1, he.symm⟩
    · exact ⟨2, he.symm⟩
  choose v hv using pick
  refine ⟨v, ?_⟩
  apply List.ext_getElem
  · simp [rowList]
  · intro i _ hi
    simpa [rowList] using hv ⟨i,hi⟩

private theorem cardinality_eq (n : ℕ) : b n = (validMatrices n).ncard := by
  classical
  have himage : matrixList '' validMatrices n = (acceptedRows n : Set _) := by
    ext rs
    constructor
    · rintro ⟨M,hM,rfl⟩
      exact (matrixList_mem n M).mpr hM
    · intro hrs
      have hh : rs ∈ acceptedRows n := hrs
      simp only [acceptedRows, List.mem_toFinset, List.mem_filter, mem_rowChoices] at hh
      have hlen : rs.length = 2*n+1 := hh.1.1
      have idx (i : Fin (2*n+1)) : i.val < rs.length := hlen.symm ▸ i.isLt
      have mk (i : Fin (2*n+1)) : ∃ v : Fin (2*n+1) → Fin 3, rowList v = rs[i.val]'(idx i) := by
        have hr := (row_iff _ n).mp (hh.1.2 _ (List.getElem_mem (idx i)))
        exact exists_rowList hr.1 hr.2.1
      choose M hM using mk
      have he : matrixList M = rs := by
        apply List.ext_getElem
        · simp [matrixList, hh.1.1]
        · intro i hi _
          have hi' : i < 2*n+1 := by simpa [matrixList] using hi
          simpa only [matrixList, List.getElem_ofFn] using hM ⟨i,hi'⟩
      exact ⟨M, (matrixList_mem n M).mp (he ▸ hrs), he⟩
  rw [← Set.ncard_image_of_injective (validMatrices n) matrixList_inj, himage, Set.ncard_coe_finset]
  exact b_eq_card n

end OMA.A109074Counting

theorem OMA.solution : OMA.R_OeisA109074_conjecture_R1.H1 :=
  OMA.A109074Counting.cardinality_eq
