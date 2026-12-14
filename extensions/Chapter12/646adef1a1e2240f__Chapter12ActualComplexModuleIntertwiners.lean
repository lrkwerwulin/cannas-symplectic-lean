import CannasHarness.Chapter12ActualComplexModuleEquivalence

/-!
# The actual all-map consequence of Cannas §12.2

For two potentially distinct real spaces and arbitrary compatible complex scalar actions,
restriction of scalars identifies the full space of complex linear maps with the real linear
subspace of intertwiners. No invertibility is required. Composition and identities use the same
underlying map. This is stronger than the old one-carrier invertible stabilizer, but does not
reprove either of the two Homework 8 homogeneous spaces.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

namespace CannasHarness.Chapter12ActualComplexModules

universe u v w
variable {V : Type u} {W : Type v} {U : Type w}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U]

/-- The true linear subspace of all intertwining maps, including singular maps. -/
def actualIntertwiners (J : ActualJ V) (K : ActualJ W) : Submodule ℝ (V →ₗ[ℝ] W) where
  carrier := {f | ∀ x : V, f (J.1 x) = K.1 (f x)}
  zero_mem' := fun _ => (map_zero K.1).symm
  add_mem' := by
    intro f g hf hg x
    change f (J.1 x) + g (J.1 x) = K.1 (f x + g x)
    rw [map_add, show f (J.1 x) = K.1 (f x) from hf x,
      show g (J.1 x) = K.1 (g x) from hg x]
  smul_mem' := by
    intro r f hf x
    change r • f (J.1 x) = K.1 (r • f x)
    rw [map_smul, show f (J.1 x) = K.1 (f x) from hf x]

theorem actual_mem_intertwiners_iff (J : ActualJ V) (K : ActualJ W) (f : V →ₗ[ℝ] W) :
    f ∈ actualIntertwiners J K ↔ ∀ x : V, f (J.1 x) = K.1 (f x) := Iff.rfl

/-- This is the actual restriction map for two already-given scalar structures. -/
def actualRestrictIntertwiner (A : ActualComplexModule V) (B : ActualComplexModule W) :
    letI := A.1
    letI := B.1
    (V →ₗ[ℂ] W) → actualIntertwiners (actualJOfComplex A) (actualJOfComplex B) := by
  letI : Module ℂ V := A.1
  letI : Module ℂ W := B.1
  letI : IsScalarTower ℝ ℂ V := A.2
  letI : IsScalarTower ℝ ℂ W := B.2
  intro f
  exact ⟨f.restrictScalars ℝ, fun x => f.map_smul Complex.I x⟩

/-- An intertwiner is scalar-linear on the original carriers by the true coordinate formula
for the complex scalar actions. There is no basis change or inverse of the map. -/
def actualExtendIntertwiner (A : ActualComplexModule V) (B : ActualComplexModule W)
    (f : actualIntertwiners (actualJOfComplex A) (actualJOfComplex B)) :
    letI := A.1
    letI := B.1
    V →ₗ[ℂ] W := by
  letI : Module ℂ V := A.1
  letI : Module ℂ W := B.1
  exact {
    toFun := f.1
    map_add' := f.1.map_add
    map_smul' := fun z x => by
      change f.1 (z • x) = z • f.1 x
      have hf : f.1 ((actualJOfComplex A).1 x) = (actualJOfComplex B).1 (f.1 x) := f.2 x
      rw [actualComplexModule_smul_formula A, actualComplexModule_smul_formula B,
        map_add, map_smul, map_smul, hf] }

/-- Restriction and extension are inverse REAL linear maps on the full Hom spaces. -/
def actualIntertwinerLinearEquiv (A : ActualComplexModule V) (B : ActualComplexModule W) :
    letI := A.1
    letI := B.1
    letI := A.2
    letI := B.2
    (V →ₗ[ℂ] W) ≃ₗ[ℝ] actualIntertwiners (actualJOfComplex A) (actualJOfComplex B) := by
  letI : Module ℂ V := A.1
  letI : Module ℂ W := B.1
  letI : IsScalarTower ℝ ℂ V := A.2
  letI : IsScalarTower ℝ ℂ W := B.2
  exact {
    toFun := actualRestrictIntertwiner A B
    invFun := actualExtendIntertwiner A B
    left_inv := fun f => LinearMap.ext fun _ => rfl
    right_inv := fun f => Subtype.ext (LinearMap.ext fun _ => rfl)
    map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)
    map_smul' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl) }

theorem actualIntertwinerLinearEquiv_apply (A : ActualComplexModule V) (B : ActualComplexModule W) :
    letI := A.1
    letI := B.1
    letI := A.2
    letI := B.2
    ∀ (f : V →ₗ[ℂ] W) (x : V), (actualIntertwinerLinearEquiv A B f).1 x = f x :=
  fun _ _ => rfl

/-- Compose the actual underlying real maps. -/
def actualIntertwinerComp (J : ActualJ V) (K : ActualJ W) (L : ActualJ U)
    (g : actualIntertwiners K L) (f : actualIntertwiners J K) : actualIntertwiners J L :=
  ⟨g.1.comp f.1, fun x => by
    change g.1 (f.1 (J.1 x)) = L.1 (g.1 (f.1 x))
    rw [show f.1 (J.1 x) = K.1 (f.1 x) from f.2 x]
    exact g.2 (f.1 x)⟩

def actualIntertwinerId (J : ActualJ V) : actualIntertwiners J J :=
  ⟨LinearMap.id, fun _ => rfl⟩

/-- Restriction sends the actual identity on the complex module to the same real identity. -/
theorem actualRestrictIntertwiner_id (A : ActualComplexModule V) :
    letI := A.1
    actualRestrictIntertwiner A A (LinearMap.id : V →ₗ[ℂ] V) =
      actualIntertwinerId (actualJOfComplex A) :=
  Subtype.ext (LinearMap.ext fun _ => rfl)

/-- Genuine composition for arbitrarily different source, middle and target spaces. -/
theorem actualRestrictIntertwiner_comp (A : ActualComplexModule V) (B : ActualComplexModule W)
    (C : ActualComplexModule U) :
    letI := A.1
    letI := B.1
    letI := C.1
    ∀ (g : W →ₗ[ℂ] U) (f : V →ₗ[ℂ] W),
      actualRestrictIntertwiner A C (g.comp f) =
        actualIntertwinerComp (actualJOfComplex A) (actualJOfComplex B) (actualJOfComplex C)
          (actualRestrictIntertwiner B C g) (actualRestrictIntertwiner A B f) :=
  fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)

#print axioms actualIntertwiners
#print axioms actualRestrictIntertwiner
#print axioms actualExtendIntertwiner
#print axioms actualIntertwinerLinearEquiv
#print axioms actualIntertwinerLinearEquiv_apply
#print axioms actualIntertwinerComp
#print axioms actualIntertwinerId
#print axioms actualRestrictIntertwiner_id
#print axioms actualRestrictIntertwiner_comp

end CannasHarness.Chapter12ActualComplexModules
