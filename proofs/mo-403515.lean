import OMAStatements.S_mo_403515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403515.main := by
  refine ⟨fun G A _ a => ?_, fun ω hω f => ?_⟩
  · -- functions on right cosets of ⟨a⟩ are exactly the left-⟨a⟩-invariant functions
    have hrel : ∀ x y : G, (QuotientGroup.rightRel (Subgroup.zpowers a)) x y ↔
        ∃ k : ℤ, a ^ k = y * x⁻¹ := by
      intro x y
      rw [QuotientGroup.rightRel_apply, Subgroup.mem_zpowers_iff]
    refine ⟨{ toFun := fun F => ⟨fun x => F (Quotient.mk _ x), fun n x => ?_⟩
              invFun := fun f => Quotient.lift f.1 (fun x y h => ?_)
              left_inv := fun F => ?_
              right_inv := fun f => ?_ }, fun F x => rfl⟩
    · apply congrArg F
      apply Quotient.sound
      show (QuotientGroup.rightRel (Subgroup.zpowers a)) (a ^ n * x) x
      exact (hrel _ _).2 ⟨-n, by group⟩
    · obtain ⟨k, hk⟩ := (hrel x y).1 h
      have hy : y = a ^ k * x := by rw [hk]; group
      rw [hy, f.2 k x]
    · funext q
      induction q using Quotient.inductionOn
      rfl
    · rfl
  · -- invariance under multiplication by ω^n  ↔  periodicity of t ↦ f (exp t) with period log ω
    constructor
    · intro h t
      have := h 1 ⟨Real.exp t, Real.exp_pos t⟩
      simp only [zpow_one] at this
      show f _ = f _
      rw [← this]
      congr 1
      apply Subtype.ext
      simp [Real.exp_add, Real.exp_log hω, mul_comm]
    · intro hper n x
      have h2 : f ⟨Real.exp (Real.log x.1 + ↑n * Real.log ω), Real.exp_pos _⟩
          = f ⟨Real.exp (Real.log x.1), Real.exp_pos _⟩ := (hper.int_mul n) (Real.log x.1)
      have e1 : Real.exp (Real.log x.1) = x.1 := Real.exp_log x.2
      have e2 : Real.exp (Real.log x.1 + ↑n * Real.log ω) = ω ^ n * x.1 := by
        rw [Real.exp_add, e1, ← Real.log_zpow, Real.exp_log (zpow_pos hω n), mul_comm]
      have l : (⟨Real.exp (Real.log x.1 + ↑n * Real.log ω), Real.exp_pos _⟩ : {x : ℝ // 0 < x})
          = ⟨ω ^ n * x.1, mul_pos (zpow_pos hω n) x.2⟩ := Subtype.ext e2
      have r : (⟨Real.exp (Real.log x.1), Real.exp_pos _⟩ : {x : ℝ // 0 < x}) = x :=
        Subtype.ext e1
      rw [← l]
      conv_rhs => rw [← r]
      exact h2
