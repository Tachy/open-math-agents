import OMAStatements.S_mo_455380
import Mathlib

open Filter
open scoped ContDiff Topology

namespace OMA.P_mo_455380
open OMA.S_mo_455380

/-- `e x + e (-x)` with the flat function `e = expNegInvGlue`. -/
noncomputable def F (x : ℝ) : ℂ := ((expNegInvGlue x + expNegInvGlue (-x) : ℝ) : ℂ)
/-- `e x - e (-x)`: equals `F` for `x ≥ 0` and `-F` for `x ≤ 0`. -/
noncomputable def G (x : ℝ) : ℂ := ((expNegInvGlue x - expNegInvGlue (-x) : ℝ) : ℂ)

lemma F_contDiff : ContDiff ℝ ∞ F := by
  unfold F
  exact Complex.ofRealCLM.contDiff.comp
    (expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp contDiff_neg))

lemma G_contDiff : ContDiff ℝ ∞ G := by
  unfold G
  exact Complex.ofRealCLM.contDiff.comp
    (expNegInvGlue.contDiff.sub (expNegInvGlue.contDiff.comp contDiff_neg))

/-- In every neighbourhood of `0` there are points on both sides. -/
lemma both_sides {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ)) :
    (∃ y ∈ s, y < 0) ∧ ∃ y ∈ s, 0 < y := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨⟨-(ε / 2), hball ?_, by linarith⟩, ⟨ε / 2, hball ?_, by linarith⟩⟩ <;>
    · rw [Metric.mem_ball, Real.dist_eq]
      rw [abs_lt]; constructor <;> linarith

end OMA.P_mo_455380

open OMA.P_mo_455380 in
theorem OMA.solution : type_of% @OMA.S_mo_455380.main := by
  refine ⟨F, G, F_contDiff, G_contDiff, ?_, ?_, ?_, ?_⟩
  · simp [F, expNegInvGlue.zero]
  · simp [G, expNegInvGlue.zero]
  · funext x
    simp only [Function.comp_apply]
    apply Quotient.sound
    rcases le_total 0 x with hx | hx
    · left
      have : expNegInvGlue (-x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      simp [F, G, this]
    · right
      have : expNegInvGlue x = 0 := expNegInvGlue.zero_of_nonpos hx
      simp [F, G, this]
  · rintro (h | h)
    · obtain ⟨s, hs, hfs⟩ := h.exists_mem
      obtain ⟨⟨y, hy, hy0⟩, -⟩ := both_sides hs
      have h1 := hfs hy
      have h2 : expNegInvGlue y = 0 := expNegInvGlue.zero_of_nonpos hy0.le
      have h3 : 0 < expNegInvGlue (-y) := expNegInvGlue.pos_of_pos (by linarith)
      simp only [F, G, h2] at h1
      have h4 := congrArg Complex.re h1
      simp at h4
      linarith
    · obtain ⟨s, hs, hfs⟩ := h.exists_mem
      obtain ⟨-, ⟨y, hy, hy0⟩⟩ := both_sides hs
      have h1 := hfs hy
      have h2 : expNegInvGlue (-y) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      have h3 : 0 < expNegInvGlue y := expNegInvGlue.pos_of_pos hy0
      simp only [F, G, h2] at h1
      have h4 := congrArg Complex.re h1
      simp at h4
      linarith
