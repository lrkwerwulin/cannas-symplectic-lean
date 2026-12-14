import CannasHarness.HW23ActualBorelRelativeHOneIso
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The literal signed relative singular H¹ of HW23(2c), with its native
complex scalar action from actual cochains and their actual kernel and range. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

noncomputable section
open Set Function
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelComplexHOne

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Smooth.HW23ActualBorelRelativeHOne
open CannasHarness.Smooth.HW23ActualBorelRelativeHOneIso
open CannasHarness.Ch17ActualKodairaThurston

section Modules

variable {X : Type*} [TopologicalSpace X] (A : Set X)

/-- The very same relative cochains, now closed under pointwise complex multiplication. -/
def actualRelativeComplexCochains (n : ℕ) : Submodule ℂ (KTSingularSimplex X n → ℂ) :=
  { (actualRelativeCochainGroup X A ℂ n).toAddSubmonoid with
    smul_mem' := by
      intro r c hc e he
      change r * c e = 0
      rw [hc e he,mul_zero] }

scoped instance actualRelativeCochainComplexModule (n : ℕ) :
    Module ℂ (ActualRelativeCochain X A ℂ n) :=
  inferInstanceAs (Module ℂ ↥(actualRelativeComplexCochains A n))

/-- The pre-existing actual signed differential commutes with coefficient scaling. -/
def actualRelativeComplexDeltaZero :
    ActualRelativeCochain X A ℂ 0 →ₗ[ℂ] ActualRelativeCochain X A ℂ 1 where
  toFun := actualRelativeDeltaZero A
  map_add' := map_add (actualRelativeDeltaZero A)
  map_smul' r v := by
    apply Subtype.ext
    funext e
    let z (i : Fin 2) := ktSingularConstant 0 (e (ktSingularVertex 1 i))
    change r * v.val (z 1) - r * v.val (z 0) = r * (v.val (z 1) - v.val (z 0))
    rw [mul_sub]

/-- All three original cofaces, with no change to the signed order. -/
def actualRelativeComplexDeltaOne :
    ActualRelativeCochain X A ℂ 1 →ₗ[ℂ] ActualRelativeCochain X A ℂ 2 where
  toFun := actualRelativeDeltaOne A
  map_add' := map_add (actualRelativeDeltaOne A)
  map_smul' r c := by
    apply Subtype.ext
    funext S
    let f (i : Fin 3) := ktSingularFace S i
    change r * c.val (f 0) - r * c.val (f 1) + r * c.val (f 2) =
      r * (c.val (f 0) - c.val (f 1) + c.val (f 2))
    rw [mul_add,mul_sub]

/-- The original additive cocycle subtype is closed under the true coefficient action. -/
def actualRelativeComplexCocycles : Submodule ℂ (ActualRelativeCochain X A ℂ 1) :=
  { (actualRelativeDeltaOne (K := ℂ) A).ker.toAddSubmonoid with
    smul_mem' := by
      intro r c hc
      change actualRelativeDeltaOne A (r • c) = 0
      change actualRelativeDeltaOne A c = 0 at hc
      have h := (actualRelativeComplexDeltaOne A).map_smul r c
      change actualRelativeDeltaOne A (r • c) = r • actualRelativeDeltaOne A c at h
      rw [h,hc,smul_zero] }

theorem actualRelativeComplexCocycles_eq_ker :
    actualRelativeComplexCocycles A = (actualRelativeComplexDeltaOne A).ker := by
  ext c
  rfl

scoped instance actualRelativeCocyclesComplexModule :
    Module ℂ (ActualRelativeCocyclesOne (K := ℂ) A) :=
  inferInstanceAs (Module ℂ ↥(actualRelativeComplexCocycles A))

/-- The old zero differential lands in the old cocycle subtype, with scalar compatibility. -/
def actualRelativeComplexDeltaIntoCocycles :
    ActualRelativeCochain X A ℂ 0 →ₗ[ℂ] ActualRelativeCocyclesOne (K := ℂ) A where
  toFun := actualRelativeDeltaIntoCocycles A
  map_add' := map_add (actualRelativeDeltaIntoCocycles A)
  map_smul' r v := Subtype.ext ((actualRelativeComplexDeltaZero A).map_smul r v)

/-- The old image is a genuine submodule under that inherited scalar action. -/
def actualRelativeComplexCoboundaries : Submodule ℂ (ActualRelativeCocyclesOne (K := ℂ) A) :=
  { (actualRelativeDeltaIntoCocycles (K := ℂ) A).range.toAddSubmonoid with
    smul_mem' := by
      intro r c hc
      obtain ⟨v,rfl⟩ := hc
      exact ⟨r • v,(actualRelativeComplexDeltaIntoCocycles A).map_smul r v⟩ }

theorem actualRelativeComplexCoboundaries_eq_range :
    actualRelativeComplexCoboundaries A = (actualRelativeComplexDeltaIntoCocycles A).range := by
  ext c
  rfl

/-- Native submodule quotient. Its relation is definitionally the old additive
quotient relation, because the additive denominator has exactly the old carrier. -/
scoped instance actualRelativeHOneComplexModule : Module ℂ (ActualRelativeHOne X A ℂ) :=
  inferInstanceAs (Module ℂ (ActualRelativeCocyclesOne (K := ℂ) A ⧸
    actualRelativeComplexCoboundaries A))

theorem actualRelativeComplexHOneClass_smul (r : ℂ)
    (c : ActualRelativeCocyclesOne (K := ℂ) A) :
    actualRelativeHOneClass A (r • c) = r • actualRelativeHOneClass A c :=
  rfl

end Modules

section Naturality

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Set X) (B : Set Y) (p : C(X,Y)) (hp : MapsTo p A B)

/-- Coefficient scaling commutes with composition on the actual simplex. -/
theorem actualRelativeCocyclesPullback_complex_smul (r : ℂ)
    (c : ActualRelativeCocyclesOne (K := ℂ) B) :
    actualRelativeCocyclesPullback A B p hp (r • c) =
      r • actualRelativeCocyclesPullback A B p hp c :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ rfl))

/-- The original relative class map is complex-linear on the original carrier. -/
def actualRelativeComplexHOnePullback :
    ActualRelativeHOne Y B ℂ →ₗ[ℂ] ActualRelativeHOne X A ℂ where
  toFun := actualRelativeHOnePullback A B p hp
  map_add' := map_add (actualRelativeHOnePullback A B p hp)
  map_smul' r ξ := by
    obtain ⟨c,rfl⟩ :=
      (QuotientAddGroup.mk'_surjective (actualRelativeDeltaIntoCocycles (K := ℂ) B).range) ξ
    change actualRelativeHOneClass A (actualRelativeCocyclesPullback A B p hp (r • c)) =
      actualRelativeHOneClass A (r • actualRelativeCocyclesPullback A B p hp c)
    rw [actualRelativeCocyclesPullback_complex_smul]

end Naturality

section Borel

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)
  (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = e₀)

include opens charts covers D e₀ h₀ h₁ in
/-- The actual Borel projection is complex-linear and bijective on relative
singular H¹, with the directly induced coefficient action on both quotients. -/
def actualBorelRelativeComplexHOneEquiv (A : Set (OrbitSpace G P)) :
    ActualRelativeHOne (OrbitSpace G P) A ℂ ≃ₗ[ℂ]
      ActualRelativeHOne (BorelSpace G P E) (borelProjection G P E ⁻¹' A) ℂ :=
  LinearEquiv.ofBijective
    (actualRelativeComplexHOnePullback _ A (actualBorelEdgeProjection G P E) (fun _ h ↦ h))
    (actualBorelRelativeHOnePullback_bijective G P E opens charts covers D e₀ h₀ h₁ ℂ A)

include opens charts covers D e₀ h₀ h₁ in
theorem actualBorelRelativeComplexHOneEquiv_apply (A : Set (OrbitSpace G P))
    (x : ActualRelativeHOne (OrbitSpace G P) A ℂ) :
    actualBorelRelativeComplexHOneEquiv G P E opens charts covers D e₀ h₀ h₁ A x =
      actualBorelRelativeHOnePullback G P E ℂ A x :=
  rfl

end Borel

#print axioms actualRelativeComplexDeltaZero
#print axioms actualRelativeComplexDeltaOne
#print axioms actualRelativeComplexCocycles_eq_ker
#print axioms actualRelativeComplexCoboundaries_eq_range
#print axioms actualRelativeComplexHOneClass_smul
#print axioms actualRelativeCocyclesPullback_complex_smul
#print axioms actualRelativeComplexHOnePullback
#print axioms actualBorelRelativeComplexHOneEquiv
#print axioms actualBorelRelativeComplexHOneEquiv_apply
end CannasHarness.Smooth.HW23ActualBorelComplexHOne
