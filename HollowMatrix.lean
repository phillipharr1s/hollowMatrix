import Mathlib

open Matrix
open Sum

-- A matrix is *hollow* if its diagonal entries are 0.
-- Thm: Any trace-free real matrix is conjugate to a hollow matrix.

-- Proof summary:
-- Let $A$ be a trace-free matrix, then either all diagonal entries are zero,
-- or else we can find $i,j$ with $A_{ii} > 0$ and $A_{jj} < 0$.
-- Let $SO(2)$ act on the $i$-th and $j$-th coordinates by conjugation.
-- Conjugating by a quarter-turn swaps the values of $A_{ii}$ and $A_{jj}$.
-- By continuity, conjugating by some smaller angle kills $A_{ii}$. etc.

-- Written without any LLM help as an experiment

set_option autoImplicit true

def hollow (A : Matrix (Fin n) (Fin n) ℝ)
  := ∀ i : Fin n, A i i = 0

-- n x n matrix with SO2 embedded in the i-th and j-th coordinates
noncomputable def SO2 (i j : Fin n) (t : ℝ)
  : Matrix (Fin n) (Fin n) ℝ
  :=
  if i = j then (1 : Matrix _ _ _)
  else
    fun x y =>
    if (x = i ∧ y = i) ∨ (x = j ∧ y = j)
      then t.cos
    else if x = j ∧ y = i
      then t.sin
    else if x = i ∧ y = j
      then -t.sin
    else (1 : Matrix _ _ _) x y

lemma sum_focus_elem_1 {I : Type u}
  [Fintype I] [DecidableEq I]
  (j:I)
  (x : I → ℝ)
  : ∑ i, x i = x j + ∑ i : {i // i ≠ j}, x i
  := by
  have eq1 := Fintype.sum_subtype_add_sum_subtype (fun k => k = j) x
  have eq2 := Fintype.sum_subsingleton (fun i : { x // x = j} => x i.1) ⟨j, rfl⟩
  rw [← eq1]
  simp_all

lemma sum_focus_elem_2 {I : Type u}
  [Fintype I] [DecidableEq I]
  {x : I → ℝ}
  (j : I)
  : ∑ i, x i = x j + ∑ i : I, (if i ≠ j then x i else 0)
  := by
  have subset_ite : ∑ i : {i // i ≠ j}, x i = ∑ i : I, (if i ≠ j then x i else 0) := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    all_goals aesop
  rw [sum_focus_elem_1 j x, subset_ite]


theorem SO2_cont : Continuous (SO2 i j) := by
  by_cases hij : i = j
  . unfold SO2 ; simp [hij] ; continuity
  apply continuous_matrix
  simp [SO2]
  intro x y
  have ite_cont (f g : ℝ → ℝ) (cond : Prop) [Decidable cond]
    (hf : Continuous f)
    (hg : Continuous g)
    : Continuous (fun a => if cond then f a else g a)
    := by by_cases cond <;> simp [*]
  simp [hij]
  repeat
    any_goals apply ite_cont
  all_goals continuity

theorem SO2_ident (i j : Fin n)
  (hij : i ≠ j)
  : SO2 i j 0 = 1
  := by
  ext x y
  simp [SO2, Matrix.one_apply]
  simp [hij]
  aesop


theorem SO2_inverse_0
  (i j : Fin n)
  (t : ℝ)
  : SO2 i j t * SO2 i j (-t) = 1
  := by
  by_cases hij : i = j
  . unfold SO2 ; simp [hij] at *
  . ext x y
    all_goals
      simp [SO2, mul_apply, Matrix.one_apply]
      all_goals by_cases hxi : x = i
      all_goals by_cases hxj : x = j
      all_goals by_cases hyi : y = i
      all_goals by_cases hyj : y = j
      all_goals
        rw [sum_focus_elem_2 i, sum_focus_elem_2 j, sum_focus_elem_2 x, sum_focus_elem_2 y]
        aesop
        try ring_nf
        try simp [Real.cos_sq_add_sin_sq]

theorem SO2_inverse
  (i j : Fin n)
  (t : ℝ)
  : (SO2 i j t)⁻¹ = SO2 i j (-t)
  := by
  apply inv_eq_right_inv
  exact SO2_inverse_0 i j t

noncomputable instance invSO2 (i j : Fin n) (t : ℝ) : Invertible (SO2 i j t) where
  invOf := SO2 i j (-t)
  invOf_mul_self := by
    have := SO2_inverse_0 i j (-t)
    simp_all
  mul_invOf_self := SO2_inverse_0 i j t

@[simp]
noncomputable def conj
  (i j : Fin n)
  (A : Matrix (Fin n) (Fin n) ℝ)
  (t : ℝ)
  : Matrix (Fin n) (Fin n) ℝ
  := SO2 i j t * A * SO2 i j (-t)

lemma conj_cont
  (A : Matrix (Fin n) (Fin n) ℝ)
  : Continuous (conj i j A)
  := by
  repeat apply Continuous.matrix_mul
  . apply SO2_cont
  . continuity
  . apply Continuous.comp SO2_cont continuous_neg

lemma SO2_swaps_diagonal
  (i j : Fin n)
  (hij : i ≠ j)
  (A : Matrix (Fin n) (Fin n) ℝ)
  : conj i j A (Real.pi/2) i i = A j j
  ∧ conj i j A (Real.pi/2) j j = A i i
  := by
  constructor
  all_goals
    unfold conj SO2
    iterate 2
      simp [mul_apply, Matrix.one_apply]
      rw [sum_focus_elem_2 i, sum_focus_elem_2 j]
      aesop
    conv in ∑ _, _ =>
      rhs ; intro x
      tactic => aesop
    aesop

lemma SO2_leaves_other_coordinates_unchanged
  (i j k : Fin n)
  (hij : i ≠ j)
  (hk : k ≠ i ∧ k ≠ j)
  (A : Matrix (Fin n) (Fin n) ℝ)
  (t : ℝ)
  : conj i j A t k k = A k k
  := by
  simp [SO2, hij, hk.1, hk.2, mul_apply, Matrix.one_apply]

theorem sum_zero_implies_pos_neg_or_all_zero
  {I : Type u} [Fintype I] [DecidableEq I]
  (x : I → ℝ)
  (sum_zero : ∑ i : I, x i = 0)
  : ((∃ i, x i > 0) ∧ (∃ j, x j < 0)) ∨ ∀ i, x i = 0
  := by
  wlog h : ∃ j, x j ≠ 0
  . push_neg at h; tauto
  obtain ⟨j, xj_not_zero⟩ := h
  wlog j_lt_zero : x j < 0 with H
  . have H2 := H (fun i => -1 * x i)
    simp_all
    have H3 := H2 j
    have : x j > 0 := by positivity
    tauto
  have := sum_focus_elem_1 j x
  have sum_pos : ∑ i : { i // i ≠ j }, x i > 0 := by linarith
  have : ∃ i, x i > 0 := by
    contrapose sum_pos
    simp_all
    apply Finset.sum_nonpos
    tauto
  tauto


noncomputable def num_nonzero_entries
  (A : Matrix (Fin n) (Fin n) ℝ)
  := Fintype.card {i | A i i ≠ 0}

theorem induction_step
    {n : Nat}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (trace_zero : A.trace = 0)
    :
    hollow A
    ∨
    ∃ B, ∃ invB : Invertible B,
    num_nonzero_entries (B * A * B⁻¹) < num_nonzero_entries A
    := by
    have h := sum_zero_implies_pos_neg_or_all_zero A.diag trace_zero
    rcases h with exists_i_pos_j_neg | all_zero
    case inr =>
      tauto
    case inl =>
      obtain ⟨i, hi⟩ := exists_i_pos_j_neg.1
      obtain ⟨j, hj⟩ := exists_i_pos_j_neg.2
      simp at hi
      simp at hj
      have hij : i ≠ j := by
        intro h
        rw [h] at hi
        linarith

      let conj_A_jj (t : ℝ) := conj i j A t j j

      have : conj_A_jj 0 < 0 := by
        simp [conj_A_jj, SO2_ident i j hij]
        tauto
      have : 0 < conj_A_jj (Real.pi/2) := by
        have := SO2_swaps_diagonal i j hij A
        aesop

      have Ajj_cont : Continuous conj_A_jj := by
        apply Continuous.matrix_elem
        apply conj_cont
      have : ContinuousOn conj_A_jj (Set.Icc 0 (Real.pi/2)) -- todo merge with last have
        := Ajj_cont.continuousOn
      have ivt : Set.Icc (conj_A_jj 0) (conj_A_jj (Real.pi/2)) ⊆ conj_A_jj '' Set.Icc 0 (Real.pi/2) := by
        apply intermediate_value_Icc
        . positivity
        . tauto

      have : 0 ∈ Set.Icc (conj_A_jj 0) (conj_A_jj (Real.pi/2))
        := by
        simp [Set.Icc_def]
        constructor
        all_goals linarith
      have : 0 ∈ conj_A_jj '' Set.Icc 0 (Real.pi/2) := by
        apply Set.mem_of_mem_of_subset
        . exact this
        . exact ivt
      obtain ⟨t, _ , ht : conj_A_jj t = 0⟩ :=
        (Set.mem_image conj_A_jj (Set.Icc 0 (Real.pi/2)) 0).mp this

      let B : Matrix (Fin n) (Fin n) ℝ := SO2 i j t
      apply Or.inr
      exists B
      exists (invSO2 i j t)

      have j_is_killed: (B * A * B⁻¹) j j = 0 := by
        simp [B]
        rw [SO2_inverse i j t]
        simp [conj_A_jj] at ht
        tauto

      have others_unchanged : ∀ k, k ≠ i ∧ k ≠ j → (B * A * B⁻¹) k k = A k k := by
        intros
        simp [B]
        rw [SO2_inverse i j t]
        apply SO2_leaves_other_coordinates_unchanged
        all_goals tauto

      unfold num_nonzero_entries
      apply Set.card_lt_card
      apply (Set.ssubset_iff_of_subset _).mpr

      all_goals simp
      . use j
        aesop
      . intro x hx
        by_cases xij : x ≠ i ∧ x ≠ j
        . have : (B * A * B⁻¹) x x = A x x := by
            apply others_unchanged x xij
          aesop
        . have : x = i ∨ x = j := by omega
          aesop

-- Note this works for 0 x 0 and 1 x 1 matrices without any special case.
-- I have no clue how.
theorem trace_zero_conj_hollow {n : Nat}
  (A : Matrix (Fin n) (Fin n) ℝ)
  (trace_zero : A.trace = 0)
  : ∃ B : Matrix (Fin n) (Fin n) ℝ,
  ∃ invB : Invertible B,
  hollow (B * A * B⁻¹)
  := by
  let inductive_hypothesis (N : ℕ) :=
    ∀ A : Matrix (Fin n) (Fin n) ℝ,
    ∀ hN : N = num_nonzero_entries A,
    ∀ trace_zero : A.trace = 0,
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
    ∃ invB : Invertible B,
    hollow (B * A * B⁻¹)
  let inductive_proof (N : ℕ) : inductive_hypothesis N := by
    induction N using Nat.strong_induction_on with
    | h N H =>
      intro A num_nonzero_N trace_zero
      cases induction_step A trace_zero with
      | inl A_hollow => use 1 ; simp ; tauto
      | inr B =>
        obtain ⟨B1, invB1, conj_hollow⟩ := B
        let m := num_nonzero_entries (B1 * A * B1⁻¹)
        have mN : m < N := by omega
        have conj_trace_zero : (B1 * A * B1⁻¹).trace = 0 := by
          rw [trace_mul_cycle, inv_mul_of_invertible]
          simp ; trivial
        obtain ⟨B2, invB2, hB2⟩ :=
          H m mN (B1 * A * B1⁻¹) rfl conj_trace_zero
        let B3 := B2 * B1
        have : hollow (B3 * A * B3⁻¹) := by
          rw [Matrix.mul_inv_rev] at *
          repeat rw [Matrix.mul_assoc] at *
          tauto
        exists B3
        exists (by apply invertibleMul)
  apply inductive_proof (num_nonzero_entries A) A rfl trace_zero

#print axioms trace_zero_conj_hollow
