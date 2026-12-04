import OMAStatements.S_mo_54288
import Mathlib

namespace OMA.P_mo_54288
open OMA.S_mo_54288

theorem full_step (s : Road) (coin : ℤ → Bool) (a c : ℤ)
    (h : ∀ x, a ≤ x → x < c → s x = true) :
    ∀ x, a ≤ x → x < c - 1 → step s coin x = true := by
  intro x hax hxc
  have h1 := h x hax (by omega)
  have h2 := h (x + 1) (by omega) (by omega)
  simp [step, moves, h1, h2]

theorem empty_step (s : Road) (coin : ℤ → Bool) (a c : ℤ)
    (h : ∀ x, a ≤ x → x < c → s x = false) :
    ∀ x, a + 1 ≤ x → x < c → step s coin x = false := by
  intro x hax hxc
  have h1 := h x (by omega) hxc
  have h2 := h (x - 1) (by omega) (by omega)
  simp [step, moves, h1, h2]

theorem full_evol (init : Road) (coins : Coins) (a c : ℤ)
    (h : ∀ x, a ≤ x → x < c → init x = true) :
    ∀ t : ℕ, ∀ x, a ≤ x → x < c - t → evolution init coins t x = true := by
  intro t
  induction t with
  | zero => intro x h1 h2; exact h x h1 (by simpa using h2)
  | succ t ih =>
    intro x h1 h2
    show step (evolution init coins t) (coins t) x = true
    exact full_step _ _ a (c - t) ih x h1 (by push_cast at h2; omega)

theorem empty_evol (init : Road) (coins : Coins) (a c : ℤ)
    (h : ∀ x, a ≤ x → x < c → init x = false) :
    ∀ t : ℕ, ∀ x, a + t ≤ x → x < c → evolution init coins t x = false := by
  intro t
  induction t with
  | zero => intro x h1 h2; exact h x (by simpa using h1) h2
  | succ t ih =>
    intro x h1 h2
    show step (evolution init coins t) (coins t) x = false
    exact empty_step _ _ (a + t) c ih x (by push_cast at h1; omega) h2

def f (n : ℕ) : Bool := decide (Nat.sqrt n % 2 = 0)

def init : Road := fun i => if 0 ≤ i then f i.toNat else !f (-i - 1).toNat

theorem count_eq (n : ℕ) : centeredCount init n = n := by
  unfold centeredCount
  have key : ∀ i : ℕ, (init (i : ℤ)).toNat + (init (-(i : ℤ) - 1)).toNat = 1 := by
    intro i
    have h1 : init (i : ℤ) = f i := by simp [init]
    have h2 : init (-(i : ℤ) - 1) = !f i := by
      simp only [init]
      rw [if_neg (by omega)]
      congr 2
      omega
    rw [h1, h2]
    cases f i <;> rfl
  simp [key]

theorem init_block (m : ℕ) (x : ℤ) (h1 : ((m * m : ℕ) : ℤ) ≤ x)
    (h2 : x < (((m + 1) * (m + 1) : ℕ) : ℤ)) : init x = decide (m % 2 = 0) := by
  generalize hq : m * m = q at h1
  generalize hr : (m + 1) * (m + 1) = r at h2
  have hx : 0 ≤ x := le_trans (by positivity) h1
  simp only [init, if_pos hx, f]
  have hs : Nat.sqrt x.toNat = m := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by rw [hr]; omega))
    · exact Nat.le_sqrt.mpr (by rw [hq]; omega)
  rw [hs]

end OMA.P_mo_54288

open OMA.P_mo_54288 in
theorem OMA.solution : type_of% @OMA.S_mo_54288.main := by
  refine ⟨init, count_eq, ?_⟩
  intro coins t b length bound
  obtain ⟨m, hmb, hmK⟩ : ∃ m : ℕ, decide (m % 2 = 0) = b ∧
      bound.natAbs + 2 * t + length + 1 ≤ m := by
    refine ⟨2 * (bound.natAbs + 2 * t + length + 1) + (if b then 0 else 1), ?_, ?_⟩
    · cases b <;> simp <;> omega
    · split <;> omega
  have hmm : m ≤ m * m := Nat.le_mul_self m
  have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
  have hblock : ∀ x, ((m * m : ℕ) : ℤ) ≤ x → x < (((m + 1) * (m + 1) : ℕ) : ℤ) →
      init x = b := fun x h1 h2 => hmb ▸ init_block m x h1 h2
  generalize hQ : m * m = Q at hmm hsq hblock
  generalize hR : (m + 1) * (m + 1) = R at hsq hblock
  refine ⟨(Q : ℤ) + t, ?_, ?_⟩
  · have := Int.le_natAbs (a := bound)
    omega
  · intro x h1 h2
    cases b with
    | true =>
      exact full_evol init coins _ _ hblock t x (by omega) (by omega)
    | false =>
      exact empty_evol init coins _ _ hblock t x (by omega) (by omega)
