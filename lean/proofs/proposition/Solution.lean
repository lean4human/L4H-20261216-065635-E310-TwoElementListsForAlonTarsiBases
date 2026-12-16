import Mathlib
import Target

open MvPolynomial

noncomputable def EdgeLists.squarefree (ι : Type*) [Fintype ι] : ι →₀ ℕ :=
  ∑ j : ι, Finsupp.single j 1

theorem EdgeLists.squarefree_apply {ι : Type*} [Fintype ι] (j : ι) :
    EdgeLists.squarefree ι j = 1 := by
  classical
  simp [EdgeLists.squarefree, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

noncomputable def EdgeLists.exponent {ι : Type*} : Option ι → (ι →₀ ℕ)
  | none => 0
  | some j => Finsupp.single j 1

theorem EdgeLists.exponent_eq_iff {ι : Type*} [Fintype ι] (f : ι → Option ι) :
    (∑ i, EdgeLists.exponent (f i)) = EdgeLists.squarefree ι ↔
      ∃ σ : Equiv.Perm ι, f = fun i => some (σ i) := by
  classical
  constructor
  · intro h
    have hcard (j : ι) : (Finset.univ.filter (fun i => f i = some j)).card = 1 := by
      have h' := congrArg (fun d : ι →₀ ℕ => d j) h
      rw [Finsupp.finsetSum_apply, EdgeLists.squarefree_apply] at h'
      rw [Finset.card_filter]
      convert h' using 2 with i hi
      cases f i <;> simp [EdgeLists.exponent, Finsupp.single_apply]
    have hu (j : ι) : ∃! i, f i = some j := by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hcard j)
      have hi_mem : i ∈ Finset.univ.filter (fun i => f i = some j) := by simp [hi]
      refine ⟨i, (Finset.mem_filter.mp hi_mem).2, ?_⟩
      intro k hk
      have hmem : k ∈ Finset.univ.filter (fun i => f i = some j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
      simpa [hi] using hmem
    choose g hg huniq using hu
    have hginj : Function.Injective g := by
      intro j k heq
      have he := (hg j).symm.trans ((congrArg f heq).trans (hg k))
      simpa using he
    have hgbij : Function.Bijective g := ⟨hginj, Finite.surjective_of_injective hginj⟩
    let σ : Equiv.Perm ι := (Equiv.ofBijective g hgbij).symm
    refine ⟨σ, funext fun i => ?_⟩
    obtain ⟨j,rfl⟩ := hgbij.2 i
    have he : σ (g j) = j := (Equiv.ofBijective g hgbij).symm_apply_apply j
    rw [hg, he]
  · rintro ⟨σ, rfl⟩
    exact Equiv.sum_comp σ (fun j => Finsupp.single j 1)

noncomputable def EdgeLists.coefficient {ι R : Type*} (M : Matrix ι ι R) (c : ι → R)
    (i : ι) : Option ι → R
  | none => c i
  | some j => M i j

noncomputable def EdgeLists.polynomial {ι R : Type*} [Fintype ι] [CommSemiring R]
    (M : Matrix ι ι R) (c : ι → R) : MvPolynomial ι R :=
  ∏ i, ∑ j : Option ι, monomial (EdgeLists.exponent j) (EdgeLists.coefficient M c i j)

theorem EdgeLists.monomial_prod {ι κ R : Type*} [CommSemiring R] (s : Finset κ)
    (e : κ → (ι →₀ ℕ)) (a : κ → R) :
    (∏ i ∈ s, (monomial (e i) (a i) : MvPolynomial ι R)) =
      monomial (∑ i ∈ s, e i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul_monomial]

theorem EdgeLists.top_coeff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (M : Matrix ι ι R) (c : ι → R) :
    (EdgeLists.polynomial M c).coeff (EdgeLists.squarefree ι) = M.permanent := by
  classical
  unfold EdgeLists.polynomial
  rw [Fintype.prod_sum, coeff_sum, ← Matrix.permanent_transpose M, Matrix.permanent]
  simp only [EdgeLists.monomial_prod, coeff_monomial, Matrix.transpose_apply]
  let t : Finset (ι → Option ι) :=
    Finset.univ.filter fun f => (∑ i, EdgeLists.exponent (f i)) = EdgeLists.squarefree ι
  have he :
      (∑ f : ι → Option ι,
        if (∑ i, EdgeLists.exponent (f i)) = EdgeLists.squarefree ι
        then ∏ i, EdgeLists.coefficient M c i (f i) else 0) =
      ∑ f ∈ t, ∏ i, EdgeLists.coefficient M c i (f i) := by
    simp [t, Finset.sum_filter]
  rw [he]
  symm
  apply Finset.sum_bij (fun σ _ (i : ι) => some (σ i))
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (EdgeLists.exponent_eq_iff _).mpr ⟨σ,rfl⟩⟩
  · intro σ _ τ _ h
    ext i
    exact Option.some.inj (congrFun h i)
  · intro f hf
    obtain ⟨σ,hσ⟩ := (EdgeLists.exponent_eq_iff _).mp (Finset.mem_filter.mp hf).2
    exact ⟨σ,Finset.mem_univ _,hσ.symm⟩
  · intro σ _
    rfl

theorem EdgeLists.degree_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (M : Matrix ι ι R) (c : ι → R) (hM : M.permanent ≠ 0) :
    (EdgeLists.polynomial M c).totalDegree = (EdgeLists.squarefree ι).degree := by
  apply le_antisymm
  · rw [Finsupp.degree_eq_sum]
    simp only [EdgeLists.squarefree_apply]
    unfold EdgeLists.polynomial
    apply (totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_monomial_le _ _).trans
    cases j <;> simp [EdgeLists.exponent]
  · apply le_totalDegree
    rw [mem_support_iff, EdgeLists.top_coeff]
    exact hM

theorem EdgeLists.eval {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (M : Matrix ι ι R) (c : ι → R) (x : ι → R) :
    eval x (EdgeLists.polynomial M c) = ∏ i, (c i + ∑ j, M i j * x j) := by
  simp only [EdgeLists.polynomial, map_prod, map_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_option]
  simp [eval_monomial, EdgeLists.exponent, EdgeLists.coefficient]

theorem EdgeLists.solve :
    ∀ (p n : ℕ), Nat.Prime p →
    ∀ A : Matrix (Fin n) (Fin (p - 1) × Fin n) (ZMod p),
    (Matrix.of (fun (i j : Fin (p - 1) × Fin n) => A i.2 j)).permanent ≠ 0 →
    ∀ S : (Fin (p - 1) × Fin n) → Finset (ZMod p), (∀ j, (S j).card = 2) →
    ∀ y : Fin n → ZMod p, ∃ x : (Fin (p - 1) × Fin n) → ZMod p,
      (∀ j, x j ∈ S j) ∧ ∀ i, ∑ j, A i j * x j = y i := by
  classical
  intro p n hp A hA S hS y
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let I := Fin (p - 1) × Fin n
  let M : Matrix I I (ZMod p) := Matrix.of fun i j => A i.2 j
  let labels : Fin (p-1) ≃ {v : ZMod p // v ≠ 0} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    change p - 1 = Fintype.card {v : ZMod p // ¬ v = 0}
    have hzero : Fintype.card {v : ZMod p // v = 0} = 1 := by
      let _ : Unique {v : ZMod p // v = 0} := ⟨⟨⟨0, rfl⟩⟩, fun v => Subtype.ext v.2⟩
      exact Fintype.card_unique
    rw [Fintype.card_subtype_compl, ZMod.card, hzero])
  let c : I → ZMod p := fun i => -y i.2 - (labels i.1).val
  have hc : (EdgeLists.polynomial M c).coeff (EdgeLists.squarefree I) ≠ 0 :=
    (EdgeLists.top_coeff M c).trans_ne hA
  obtain ⟨x,hx,hnonzero⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (EdgeLists.polynomial M c) (EdgeLists.squarefree I) hc (EdgeLists.degree_eq M c hA) S
      (fun j => by rw [EdgeLists.squarefree_apply, hS]; decide)
  refine ⟨x,hx,fun i => ?_⟩
  by_contra h
  let v : {v : ZMod p // v ≠ 0} := ⟨(∑ j, A i j * x j) - y i, sub_ne_zero.mpr h⟩
  let r := labels.symm v
  have hlabel : (labels r).val = (∑ j, A i j * x j) - y i :=
    congrArg Subtype.val (labels.apply_symm_apply v)
  apply hnonzero
  rw [EdgeLists.eval]
  apply Finset.prod_eq_zero (Finset.mem_univ (r,i))
  change -y i - (labels r).val + (∑ j, A i j * x j) = 0
  rw [hlabel]
  ring

theorem wishpool_solution : wishpool_target_prop := EdgeLists.solve
