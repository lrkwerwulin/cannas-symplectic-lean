import CannasHarness.Chapter28NativeActualInvolutionFixedSlice
import CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookHalfTurnCriticalTest
open CannasHarness.Chapter28NativeFiniteInvolutionAverage
open CannasHarness.Chapter28NativeActualInvolutionFixedSlice
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet

def actualBookHalfClock : ActualBookUnitCircle := actualBookUnitCircleClock (1/2)

theorem actualBookHalfClock_mul_self : actualBookHalfClock * actualBookHalfClock = 1 := by
  change (((1/2 : ℝ) : AddCircle (1:ℝ)) + ((1/2 : ℝ) : AddCircle (1:ℝ))) = 0
  rw [← AddCircle.coe_add]
  have h : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  rw [h]
  exact AddCircle.coe_period _

variable {n : ℕ}
local notation "C" => ActualBookUnitCircle
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
local instance : ChartedSpace ℝ C := actualBookUnitCircleChartedSpace

def actualBookHalfTurnElement (z : Fin n → ℤ) : T :=
  actualBookUnitCircleAlong z actualBookHalfClock

theorem actualBookHalfTurnElement_mul_self (z : Fin n → ℤ) :
    actualBookHalfTurnElement z * actualBookHalfTurnElement z = 1 := by
  change actualBookUnitCircleAlong z actualBookHalfClock *
      actualBookUnitCircleAlong z actualBookHalfClock = 1
  rw [← map_mul,actualBookHalfClock_mul_self,map_one]

variable {M : Type*} [MulAction (ActualBookUnitTorus n) M]

def actualBookHalfTurn (z : Fin n → ℤ) (p : M) : M := actualBookHalfTurnElement z • p

theorem actualBookHalfTurn_involutive (z : Fin n → ℤ) :
    Involutive (actualBookHalfTurn (M:=M) z) := by
  intro p
  change actualBookHalfTurnElement z • (actualBookHalfTurnElement z • p) = p
  rw [← mul_smul,actualBookHalfTurnElement_mul_self,one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)

def actualBookHalfTurnJet (z : Fin n → ℤ) (p : M) : E →L[ℝ] E :=
  nativeFiniteInvolutionJet (actualBookHalfTurn z) p

theorem actualBookHalfTurn_contMDiff (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ContMDiff I I ∞ (actualBookHalfTurn (M:=M) z) := by
  have h : ContMDiff I (ModelWithCorners.prod IT I) ∞ (fun q : M ↦ (actualBookHalfTurnElement z,q)) :=
    contMDiff_const.prodMk contMDiff_id
  exact hAct.comp h

omit [MulAction (ActualBookUnitTorus n) M] in
theorem actualBookScalarMomentAlong_contMDiff (μ : M → V) (z : Fin n → ℤ)
    (hμ : ContMDiff I 𝓘(ℝ,V) ∞ μ) :
    ContMDiff I IR ∞ (actualBookScalarMomentAlong μ z) :=
  (ContinuousLinearMap.apply ℝ ℝ (actualBookIntegralLieEmbedding n z)).contMDiff.comp hμ

def actualBookHeightJet (μ : M → V) (z : Fin n → ℤ) (p : M) : E →L[ℝ] ℝ :=
  mfderiv I IR (actualBookScalarMomentAlong μ z) p

theorem actualBookHalfTurn_heightJet_comp (μ : M → V) (z : Fin n → ℤ) (p : M)
    (hp : actualBookHalfTurn z p = p)
    (hAct : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (hInv : ∀ (g : T) (q : M), μ (g • q) = μ q)
    (hμ : ContMDiff I 𝓘(ℝ,V) ∞ μ) :
    (actualBookHeightJet (E:=E) μ z p).comp (actualBookHalfTurnJet (E:=E) z p) = actualBookHeightJet (E:=E) μ z p := by
  let h := actualBookScalarMomentAlong μ z
  let f := actualBookHalfTurn (M:=M) z
  let A := actualBookHalfTurnJet (E:=E) z p
  let δ := actualBookHeightJet (E:=E) μ z p
  have hE : h ∘ f = h := by
    funext q
    exact congrArg (fun a : V ↦ a (actualBookIntegralLieEmbedding n z)) (hInv (actualBookHalfTurnElement z) q)
  have hh : HasMFDerivAt I IR h p δ :=
    ((actualBookScalarMomentAlong_contMDiff μ z hμ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hp' : f p = p := hp
  have hh' : HasMFDerivAt I IR h (f p) δ :=
    (congrArg (fun q : M ↦ HasMFDerivAt I IR h q δ) hp').symm ▸ hh
  have hf : HasMFDerivAt I I f p A :=
    ((actualBookHalfTurn_contMDiff z hAct).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc : HasMFDerivAt I IR (h ∘ f) p (δ.comp A) := hh'.comp p hf
  have hc' : HasMFDerivAt I IR h p (δ.comp A) := hE ▸ hc
  exact hc'.mfderiv.symm.trans hh.mfderiv

/-- At an actual half-turn-fixed point, the original scalar moment
has zero derivative in every genuine anti-fixed direction. This
does not say that the point itself is critical. -/
theorem actualBookHalfTurn_heightJet_odd_zero (μ : M → V) (z : Fin n → ℤ) (p : M)
    (hp : actualBookHalfTurn z p = p)
    (hAct : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (hInv : ∀ (g : T) (q : M), μ (g • q) = μ q)
    (hμ : ContMDiff I 𝓘(ℝ,V) ∞ μ)
    (v : E) (hv : actualBookHalfTurnJet (E:=E) z p v = -v) :
    actualBookHeightJet (E:=E) μ z p v = 0 := by
  have h := congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
    (actualBookHalfTurn_heightJet_comp μ z p hp hAct hInv hμ)
  change actualBookHeightJet (E:=E) μ z p (actualBookHalfTurnJet (E:=E) z p v) = actualBookHeightJet (E:=E) μ z p v at h
  rw [hv,map_neg] at h
  have he : actualBookHeightJet (E:=E) μ z p v + actualBookHeightJet (E:=E) μ z p v = 0 :=
    (congrArg (fun a : ℝ ↦ a + actualBookHeightJet (E:=E) μ z p v) h.symm).trans (neg_add_cancel _)
  rw [← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

/-- The original restricted Hamiltonian contraction itself has
zero pairing with the actual odd tangent at the half-turn fixed
point; no model symplectic form is substituted. -/
theorem actualBookHalfTurn_originalHamiltonian_odd_zero
    (μ : M → V) (Omega : M → E →L[ℝ] E →L[ℝ] ℝ) (z : Fin n → ℤ) (p : M)
    (hp : actualBookHalfTurn z p = p)
    (hAct : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (hInv : ∀ (g : T) (q : M), μ (g • q) = μ q)
    (hμ : ContMDiff I 𝓘(ℝ,V) ∞ μ)
    (hHam : ∀ (q : M) (X : D) (u : E),
      Omega q (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) q X) u =
        (show E →L[ℝ] ℝ from mfderiv I IR (fun x ↦ μ x X) q) u)
    (v : E) (hv : actualBookHalfTurnJet (E:=E) z p v = -v) :
    Omega p ((mfderiv IR I (fun a : C ↦ actualBookCircleRestrictedAction z (a,p)) 1) (1:ℝ)) v = 0 := by
  have h := actualBookCircleRestrictedHamiltonian z hAct μ Omega hHam p 1 v
  have he := congrArg (fun f : M → ℝ ↦ (show E →L[ℝ] ℝ from mfderiv I IR f p) v)
    (actualBookCircleRestrictedMoment_eval_one μ z)
  exact h.trans (he.trans (actualBookHalfTurn_heightJet_odd_zero μ z p hp hAct hInv hμ v hv))

/-- Criticality at an actual half-turn-fixed point may be tested
using actual curves on the constructed fixed slice. This tests
the true original dμ_z, not a projection of a guessed normal form. -/
theorem actualBookHalfTurn_critical_iff_fixedSlice_curveJets
    (μ : M → V) (z : Fin n → ℤ) (p : M)
    (hp : actualBookHalfTurn z p = p)
    (hAct : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (hInv : ∀ (g : T) (q : M), μ (g • q) = μ q)
    (hμ : ContMDiff I 𝓘(ℝ,V) ∞ μ)
    (W : ActualInvolutionFixedSlice (E:=E) (actualBookHalfTurn z) p) :
    actualBookHeightJet (E:=E) μ z p = 0 ↔
      ∀ v : E, actualBookHalfTurnJet (E:=E) z p v = v →
        (show ℝ →L[ℝ] ℝ from mfderiv IR IR
          (fun t : ℝ ↦ actualBookScalarMomentAlong μ z (W.chart.symm (t • v))) 0) (1:ℝ) = 0 := by
  let A := actualBookHalfTurnJet (E:=E) z p
  let h := actualBookScalarMomentAlong μ z
  let δ := actualBookHeightJet (E:=E) μ z p
  have hh : HasMFDerivAt I IR h p δ :=
    ((actualBookScalarMomentAlong_contMDiff μ z hμ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hA : Involutive A := nativeFiniteInvolutionJet_involutive (E:=E)
    (actualBookHalfTurn z) (actualBookHalfTurn_involutive z) (actualBookHalfTurn_contMDiff z hAct) p hp
  have readJet (v : E) (hv : A v = v) :
      (show ℝ →L[ℝ] ℝ from mfderiv IR IR
        (fun t : ℝ ↦ h (W.chart.symm (t • v))) 0) (1:ℝ) = δ v := by
    let γ : ℝ → M := fun t ↦ W.chart.symm (t • v)
    let L := ContinuousLinearMap.toSpanSingleton ℝ v
    have h0 : γ 0 = p := by simp only [γ,zero_smul,W.center_inverse]
    have hd : HasMFDerivAt I IR h (γ 0) δ :=
      (congrArg (fun q : M ↦ HasMFDerivAt I IR h q δ) h0).symm ▸ hh
    have hg : HasMFDerivAt IR I γ 0 L :=
      (actualInvolutionFixedSlice_curve (actualBookHalfTurn z) p W v hv).2
    have hd' : (show ℝ →L[ℝ] ℝ from mfderiv IR IR (h ∘ γ) 0) = δ.comp L :=
      (hd.comp 0 hg).mfderiv
    refine (congrArg (fun B : ℝ →L[ℝ] ℝ ↦ B (1:ℝ)) hd').trans ?_
    change δ ((1:ℝ) • v) = δ v
    rw [one_smul]
  refine ⟨?_,?_⟩
  · intro hd v hv
    exact (readJet v hv).trans (congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd)
  · intro htest
    apply ContinuousLinearMap.ext
    intro v
    have he : δ (finiteInvolutionEven A v) = 0 :=
      (readJet _ (finiteInvolutionEven_eigen A hA v)).symm.trans
        (htest _ (finiteInvolutionEven_eigen A hA v))
    have ho : δ (finiteInvolutionOdd A v) = 0 :=
      actualBookHalfTurn_heightJet_odd_zero μ z p hp hAct hInv hμ _
        (finiteInvolutionOdd_eigen A hA v)
    have hx : δ (finiteInvolutionEven A v + finiteInvolutionOdd A v) = δ v :=
      congrArg δ (finiteInvolutionEven_add_odd A v)
    rw [map_add,he,ho,zero_add] at hx
    exact hx.symm

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

/-- The raw original action provides the local chart used in the
critical test, provided the point is fixed by its actual half-turn. -/
theorem exists_actualBookHalfTurnFixedSlice [CompleteSpace E] (z : Fin n → ℤ) (p : M)
    (hp : actualBookHalfTurn z p = p)
    (hAct : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    Nonempty (ActualInvolutionFixedSlice (E:=E) (actualBookHalfTurn z) p) :=
  exists_actualInvolutionFixedSlice _ (actualBookHalfTurn_involutive z) (actualBookHalfTurn_contMDiff z hAct) p hp

#print axioms actualBookHalfClock_mul_self
#print axioms actualBookHalfTurn_involutive
#print axioms actualBookHalfTurn_heightJet_comp
#print axioms actualBookHalfTurn_heightJet_odd_zero
#print axioms actualBookHalfTurn_originalHamiltonian_odd_zero
#print axioms actualBookHalfTurn_critical_iff_fixedSlice_curveJets
#print axioms exists_actualBookHalfTurnFixedSlice
end CannasHarness.Chapter28ActualBookHalfTurnCriticalTest
