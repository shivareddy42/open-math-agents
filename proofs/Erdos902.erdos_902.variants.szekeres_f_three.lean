import FormalConjectures.ErdosProblems.«902»

-- Credit: @shivareddy42

namespace OMA.Szekeres

open Finset Erdos902

private theorem dominate_subset {m n : ℕ} {G : Digraph (Fin m)} (hm : n ≤ m)
    (hS : HasPropertyS G n) (s : Finset (Fin m)) (hs : s.card ≤ n) :
    ∃ x ∉ s, ∀ y ∈ s, G.Adj x y := by
  obtain ⟨t, hst, _, ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by simpa using hm)
  obtain ⟨x, hx, h⟩ := hS t ht
  exact ⟨x, fun hxs => hx (hst hxs), fun y hy => h y (hst hy)⟩

/-- At some vertex of any nonempty subtournament, the out-degree is at least the in-degree. -/
private theorem small_indegree {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hT : G.IsTournament) (D : Finset V) (hne : D.Nonempty) :
    ∃ x ∈ D, 2 * (D.filter fun y => G.Adj y x).card + 1 ≤ D.card := by
  classical
  let i (x : V) := (D.filter fun y => G.Adj y x).card
  let o (x : V) := (D.filter fun y => G.Adj x y).card
  have balance : ∑ x ∈ D, i x = ∑ x ∈ D, o x := by
    simp only [i, o, card_filter]
    rw [sum_comm]
  obtain ⟨x,hx,hio⟩ : ∃ x ∈ D, i x ≤ o x := by
    by_contra! h
    exact (ne_of_lt (sum_lt_sum_of_nonempty hne h)) balance.symm
  have split : (D.filter fun y => G.Adj y x) ∪ (D.filter fun y => G.Adj x y) = D.erase x := by
    ext y
    by_cases he : y = x
    · subst y; simp [hT.1]
    · simp [he, hT.2 y x he]
      tauto
  have disj : Disjoint (D.filter fun y => G.Adj y x) (D.filter fun y => G.Adj x y) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    have h := (mem_filter.mp hy).2
    have ne : y ≠ x := fun e => hT.1 x (e ▸ h)
    exact (hT.2 y x ne).mp h (mem_filter.mp hy').2
  have hsum : i x + o x + 1 = D.card := by
    rw [← card_erase_add_one hx, ← split, card_union_of_disjoint disj]
  exact ⟨x, hx, by change 2 * i x + 1 ≤ D.card; omega⟩

open scoped Classical in
/-- Szekeres and Szekeres (1965). Count common predecessors, starting with sets
of size less than n and inducting backwards to the empty set. -/
private theorem host_bound {m n : ℕ} (hm : n ≤ m) (G : Digraph (Fin m))
    (hT : G.IsTournament) (hS : HasPropertyS G n) :
    ∀ d (A : Finset (Fin m)), A.card + d < n →
      (n + 2) * 2 ^ d ≤ (univ.filter fun y => ∀ a ∈ A, G.Adj y a).card + 1 := by
  classical
  intro d
  induction d with
  | zero =>
    intro A hA
    let D := univ.filter fun y => ∀ a ∈ A, G.Adj y a
    simp only [pow_zero, mul_one]
    change n + 2 ≤ D.card + 1
    by_contra! h
    obtain ⟨z, _, hz⟩ := dominate_subset hm hS D (by omega)
    obtain ⟨y, hy, hyall⟩ := dominate_subset hm hS (insert z A)
      ((card_insert_le z A).trans (by omega))
    have hyD : y ∈ D := mem_filter.mpr ⟨mem_univ _, fun a ha => hyall a (mem_insert_of_mem ha)⟩
    have hyz := hyall z (mem_insert_self _ _)
    have hne : y ≠ z := fun e => hy (e ▸ mem_insert_self _ _)
    exact (hT.2 y z hne).mp hyz (hz y hyD)
  | succ d ih =>
    intro A hA
    let D := univ.filter fun y => ∀ a ∈ A, G.Adj y a
    obtain ⟨u, _, hu⟩ := dominate_subset hm hS A (by omega)
    obtain ⟨x,hx,hdeg⟩ := small_indegree G hT D ⟨u, mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    have hcard := card_insert_le x A
    have hv := ih (insert x A) (by omega)
    have eqset : (univ.filter fun y => ∀ a ∈ insert x A, G.Adj y a) =
        D.filter (fun y => G.Adj y x) := by ext y; simp [D, and_comm]
    rw [eqset] at hv
    change (n+2) * 2^(d+1) ≤ D.card + 1
    rw [pow_succ, ← mul_assoc]
    omega

theorem order_bound {m n : ℕ} (hn : 0 < n) (hm : n ≤ m) (G : Digraph (Fin m))
    (hT : G.IsTournament) (hS : HasPropertyS G n) : (n+2)*2^(n-1) ≤ m+1 := by
  simpa using host_bound hm G hT hS (n-1) ∅ (by simp; omega)

end OMA.Szekeres

open Erdos902 Finset

private theorem nineteen : ∃ G : Digraph (Fin 19), G.IsTournament ∧ HasPropertyS G 3 := by
  let Q : Finset (Fin 19) := {1, 4, 5, 6, 7, 9, 11, 16, 17}
  let G : Digraph (Fin 19) := ⟨fun a b => b - a ∈ Q⟩
  refine ⟨G, ⟨by decide, by decide⟩, ?_⟩
  -- Translation by the first vertex leaves only two offsets to check.
  have cover : ∀ i j : Fin 19, ∃ t : Fin 19, -t ∈ Q ∧ i - t ∈ Q ∧ j - t ∈ Q := by
    decide +kernel
  intro E hE
  obtain ⟨a, b, c, _, _, _, rfl⟩ := card_eq_three.mp hE
  obtain ⟨t, h0, h1, h2⟩ := cover (b - a) (c - a)
  have allAdj : ∀ e ∈ ({a,b,c} : Finset (Fin 19)), G.Adj (a+t) e := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    change e - (a+t) ∈ Q
    rcases he with rfl | rfl | rfl
    · simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using h0
    · simpa only [sub_add_eq_sub_sub] using h1
    · simpa only [sub_add_eq_sub_sub] using h2
  exact ⟨a+t, fun h => (show ¬ G.Adj (a+t) (a+t) from fun hloop =>
    (show (0 : Fin 19) ∉ Q by decide) (by simpa [G] using hloop)) (allAdj _ h), allAdj⟩

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.szekeres_f_three := by
  have h19 : 19 ∈ {m : ℕ | 3 ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G 3} :=
    ⟨by decide, nineteen⟩
  apply le_antisymm (Nat.sInf_le h19)
  apply le_csInf ⟨19, h19⟩
  rintro m ⟨hm, G, hT, hS⟩
  have h := OMA.Szekeres.order_bound (by decide : 0 < 3) hm G hT hS
  omega
