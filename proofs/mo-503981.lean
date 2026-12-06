import OMAStatements.S_mo_503981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503981.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro a p
    have h10 := p.property.1
    obtain ⟨p, h10', hd⟩ := p
    change (!![p 0 0, (a : R) * p 0 1; 0, p 1 1] : Matrix (Fin 2) (Fin 2) R) =
      OMA.S_mo_503981.cocharacter a * p * OMA.S_mo_503981.cocharacter a⁻¹
    conv_rhs => rw [Matrix.eta_fin_two p, h10']
    simp only [OMA.S_mo_503981.cocharacter, Matrix.mul_fin_two]
    have hi : ((a⁻¹ : Rˣ) : R) * a = 1 := Units.inv_mul a
    have hi2 : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linear_combination (-p 0 0) * hi2
  · intro a
    constructor
    · intro h
      have h1 := h (⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, 1)
      have h2 := congrArg (fun q => q.1.val 0 1) h1
      simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.diagonalAction,
        OMA.S_mo_503981.contract] at h2
      have : (a : R) = 1 := by
        have h3 : (a : R) * a = a * 1 := by rw [mul_one]; simpa using h2
        exact a.isUnit.mul_left_cancel h3
      exact Units.ext this
    · intro h q
      subst h
      simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.diagonalAction,
        OMA.S_mo_503981.contract]
  · intro a q
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.diagonalAction,
          OMA.S_mo_503981.sourceAction, OMA.S_mo_503981.contract, mul_assoc]
    · simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.diagonalAction,
        OMA.S_mo_503981.sourceAction]
