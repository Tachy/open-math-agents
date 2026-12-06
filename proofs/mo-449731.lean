import OMAStatements.S_mo_449731
import Mathlib

open CategoryTheory

namespace OMA.X_mo_449731

/-- Codiscrete category on `Bool`. -/
def T : Type := Bool

instance : Category.{0} T where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def pT : T ⥤ Discrete PUnit where
  obj _ := ⟨PUnit.unit⟩
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := rfl

instance (a b : T) : Subsingleton (a ⟶ b) := ⟨fun _ _ => rfl⟩

instance {R S : Discrete PUnit} : Subsingleton (R ⟶ S) :=
  ⟨fun _ _ => Subsingleton.elim _ _⟩

instance {R S : Discrete PUnit} {a b : T} (f : R ⟶ S) (φ : a ⟶ b) : pT.IsHomLift f φ :=
  CategoryTheory.IsHomLift.of_fac pT f φ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

instance {R S : Discrete PUnit} {a b : T} (f : R ⟶ S) (φ : a ⟶ b) : pT.IsCartesian f φ where
  universal_property φ' := ⟨PUnit.unit, ⟨inferInstance, rfl⟩, fun _ _ => rfl⟩

instance {R S : Discrete PUnit} {a b : T} (f : R ⟶ S) (φ : a ⟶ b) : pT.IsStronglyCartesian f φ where
  universal_property' g φ' := ⟨PUnit.unit, ⟨inferInstance, rfl⟩, fun _ _ => rfl⟩

instance : pT.IsFibered where
  exists_isCartesian' {a} {R} f := ⟨a, 𝟙 a, inferInstance⟩
  comp _ _ _ _ := inferInstance

abbrev BB : Cat.{0, 0} := Cat.of (Discrete PUnit)

abbrev XB : BasedCategory.{0, 0} BB := BasedCategory.ofFunctor pT

theorem sc (a a' : T) (b R : Discrete PUnit) (f : b ⟶ pT.obj a) (φ : a' ⟶ a) :
    pT.IsStronglyCartesian f φ := inferInstance

theorem cc (a a' : T) (b b' : Discrete PUnit) (f : b ⟶ b') (g : a ⟶ a') :
    pT.IsCartesian f g := inferInstance

theorem fib : XB.p.IsFibered := inferInstanceAs pT.IsFibered

end OMA.X_mo_449731

open OMA.X_mo_449731 in
theorem OMA.solution : type_of% @OMA.S_mo_449731.main := by
  let K : OMA.S_mo_449731.Cleavage XB := fun a b f =>
    { source := a, hom := PUnit.unit, isCartesian := sc a a b b f PUnit.unit }
  let K' : OMA.S_mo_449731.Cleavage XB := fun a b f =>
    { source := (!(a : Bool) : Bool), hom := PUnit.unit,
      isCartesian := sc a (!(a : Bool) : Bool) b b f PUnit.unit }
  refine ⟨BB, XB, XB, K, K', BasedFunctor.id XB, fib, fib, ?_, ?_⟩
  · intro a a' b b' f g _
    exact cc a a' b b' f g
  · refine ⟨(true : Bool), ⟨PUnit.unit⟩, 𝟙 _, ?_⟩
    intro h
    have h2 : (true : Bool) = false := congrArg CategoryTheory.Comma.left h
    exact Bool.noConfusion h2
