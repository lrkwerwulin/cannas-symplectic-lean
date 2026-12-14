import CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
import CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
import CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitNativePeriodJet
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet

variable {n : ℕ} {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

local notation "C" => ActualBookUnitCircle
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
local instance : IsManifold IT ∞ T := actualBookUnitTorus_isManifold n
local instance : ChartedSpace ℝ C := actualBookUnitCircleChartedSpace
attribute [local instance] actualBookUnitCircle_isManifold

/-- The restricted dual is literally precomposition with the exact
signed native cocharacter on the same vector moment. -/
def actualBookCircleDualRestriction (z : Fin n → ℤ) : V →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ ℝ D ℝ).flip (actualBookUnitCircleAlongLinear z)

def actualBookCircleRestrictedMoment (μ : M → V) (z : Fin n → ℤ) (p : M) : ℝ →L[ℝ] ℝ :=
  actualBookCircleDualRestriction z (μ p)

omit [TopologicalSpace M] in
theorem actualBookCircleRestrictedMoment_eval_one (μ : M → V) (z : Fin n → ℤ) :
    (fun q ↦ actualBookCircleRestrictedMoment μ z q 1) = actualBookScalarMomentAlong μ z := by
  funext q
  change μ q ((1:ℝ) • actualBookIntegralLieEmbedding n z) = _
  exact congrArg (μ q : D → ℝ) (one_smul ℝ _)

theorem actualBookCircleRestrictedMoment_contMDiff (μ : M → V)
    (hμ : ContMDiff IE 𝓘(ℝ,V) ∞ μ) (z : Fin n → ℤ) :
    ContMDiff IE 𝓘(ℝ,ℝ →L[ℝ] ℝ) ∞ (actualBookCircleRestrictedMoment μ z) :=
  (actualBookCircleDualRestriction z).contMDiff.comp hμ

variable [MulAction (ActualBookUnitTorus n) M]

/-- Group-law restriction. The type and the points of M are unchanged,
and this uses the actual ambient integer circle homomorphism. -/
@[implicit_reducible]
def actualBookRestrictedCircleMulAction (z : Fin n → ℤ) : MulAction C M :=
  MulAction.compHom M (actualBookUnitCircleAlong z)

def actualBookCircleRestrictedAction (z : Fin n → ℤ) (g : C × M) : M :=
  actualBookUnitCircleAlong z g.1 • g.2

omit [TopologicalSpace M] in
theorem actualBookCircleRestrictedAction_smul (z : Fin n → ℤ) (a : C) (p : M) :
    letI := actualBookRestrictedCircleMulAction (M:=M) z
    a • p = actualBookCircleRestrictedAction z (a,p) := rfl

omit [TopologicalSpace M] in
theorem actualBookCircleRestrictedAction_clock (z : Fin n → ℤ) (t : ℝ) (p : M) :
    actualBookCircleRestrictedAction z (actualBookUnitCircleClock t,p) =
      actualBookUnitTimeParameter n (t • actualBookIntegralLieEmbedding n z) • p := by
  exact congrArg (fun g : T ↦ g • p) (actualBookUnitCircleAlong_literal_phase z t)


theorem actualBookCircleRestrictedAction_contMDiff (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ContMDiff (ModelWithCorners.prod IR IE) IE ∞ (actualBookCircleRestrictedAction (M:=M) z) := by
  have h : ContMDiff (ModelWithCorners.prod IR IE) (ModelWithCorners.prod IT IE) ∞
      (fun gp : C × M ↦ (actualBookUnitCircleAlong z gp.1,gp.2)) :=
    ((actualBookUnitCircleAlong_contMDiff z).comp contMDiff_fst).prodMk contMDiff_snd
  exact hAct.comp h

/-- The orbit differential uses exactly the ambient native orbit
map at its identity and the original cocharacter, not an independent
clock on another Hamiltonian manifold. -/
theorem actualBookCircleRestrictedOrbit_hasMFDerivAt (z : Fin n → ℤ) (p : M)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    HasMFDerivAt IR IE (fun g : C ↦ actualBookCircleRestrictedAction z (g,p)) 1
      ((actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) p).comp
        (actualBookUnitCircleAlongLinear z)) := by
  let f := fun g : T ↦ g • p
  let σ := actualBookUnitCircleAlong z
  have hs : ContMDiff IT (ModelWithCorners.prod IT IE) ∞ (fun g : T ↦ (g,p)) := contMDiff_id.prodMk contMDiff_const
  have hf : ContMDiff IT IE ∞ f := hAct.comp hs
  have h₀ : HasMFDerivAt IT IE f (1:T) (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) p) :=
    (hf.mdifferentiableAt (x:=(1:T)) (by simp)).hasMFDerivAt
  have h1 : σ (1:C) = (1:T) := map_one σ
  have h₁ : HasMFDerivAt IT IE f (σ 1) (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) p) :=
    h1.symm ▸ h₀
  exact h₁.comp (1:C) (actualBookUnitCircleAlong_hasMFDerivAt z 1)

omit [TopologicalSpace M] in
theorem actualBookCircleRestrictedMoment_invariant (μ : M → V)
    (hInv : ∀ (g : T) (p : M), μ (g • p) = μ p) (z : Fin n → ℤ) (g : C) (p : M) :
    actualBookCircleRestrictedMoment μ z (actualBookCircleRestrictedAction z (g,p)) =
      actualBookCircleRestrictedMoment μ z p := by
  unfold actualBookCircleRestrictedMoment actualBookCircleRestrictedAction
  rw [hInv]

/-- The original signed equation transfers to every rank-one Lie
vector, using the original tangent form. This statement assumes the
original action smooth on the explicit native book torus atlas. -/
theorem actualBookCircleRestrictedHamiltonian (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (Omega : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (p : M) (X : D) (v : E),
      Omega p (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) p X) v =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun q ↦ μ q X) p) v)
    (p : M) (Y : ℝ) (v : E) :
    Omega p ((mfderiv IR IE (fun g : C ↦ actualBookCircleRestrictedAction z (g,p)) 1) Y) v =
      (show E →L[ℝ] ℝ from mfderiv IE IR (fun q ↦ actualBookCircleRestrictedMoment μ z q Y) p) v := by
  have hD : (show ℝ →L[ℝ] E from mfderiv IR IE
      (fun g : C ↦ actualBookCircleRestrictedAction z (g,p)) 1) =
        (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) p).comp (actualBookUnitCircleAlongLinear z) :=
    (actualBookCircleRestrictedOrbit_hasMFDerivAt z p hAct).mfderiv
  exact (congrArg (fun A : ℝ →L[ℝ] E ↦ Omega p (A Y) v) hD).trans
    (hHam p (actualBookUnitCircleAlongLinear z Y) v)

omit [TopologicalSpace M] [MulAction (ActualBookUnitTorus n) M] in
/-- In particular the native restricted moment's minimum fiber is
the exact original extreme fiber for an exposing cocharacter. No
connectedness of this fiber is asserted here. -/
theorem actualBookExposedCircleRestrictedMoment_same_minimum (μ : M → V) (p : M) (z : Fin n → ℤ)
    (hz : actualBookIntegralLieEmbedding n z ∈ actualStrictVertexLieDirections (range μ) (μ p)) :
    let h := fun q ↦ actualBookCircleRestrictedMoment μ z q 1
    IsMinOn h univ p ∧ h ⁻¹' {h p} = μ ⁻¹' {μ p} := by
  let f := fun q ↦ actualBookCircleRestrictedMoment μ z q 1
  change IsMinOn f univ p ∧ f ⁻¹' {f p} = μ ⁻¹' {μ p}
  have he : f = actualBookScalarMomentAlong μ z := actualBookCircleRestrictedMoment_eval_one μ z
  rw [he]
  obtain ⟨hm,hf,_⟩ := actualBookStrictDirection_literal_minimum_fiber μ p z hz
  exact ⟨hm,hf⟩

#print axioms actualBookCircleRestrictedMoment_eval_one
#print axioms actualBookCircleRestrictedMoment_contMDiff
#print axioms actualBookCircleRestrictedAction_smul
#print axioms actualBookCircleRestrictedAction_clock
#print axioms actualBookCircleRestrictedAction_contMDiff
#print axioms actualBookCircleRestrictedOrbit_hasMFDerivAt
#print axioms actualBookCircleRestrictedMoment_invariant
#print axioms actualBookCircleRestrictedHamiltonian
#print axioms actualBookExposedCircleRestrictedMoment_same_minimum
end CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
