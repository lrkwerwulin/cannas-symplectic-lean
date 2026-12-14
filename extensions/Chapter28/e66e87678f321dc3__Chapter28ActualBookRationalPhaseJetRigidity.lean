import CannasHarness.Chapter28NativeCyclicWindowFirstJetRigidity
import CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
open CannasHarness.Chapter28NativeCyclicWeightedAverage
open CannasHarness.Chapter28NativeCyclicWindowFirstJetRigidity
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction

def actualBookRationalClock (k : ℤ) (m : ℕ) : ActualBookUnitCircle :=
  actualBookUnitCircleClock ((k : ℝ)/(m : ℝ))

theorem actualBookRationalClock_pow (k : ℤ) (m : ℕ) (hm : 0 < m) :
    actualBookRationalClock k m ^ m = 1 := by
  change m • ((((k:ℝ)/(m:ℝ)) : ℝ) : AddCircle (1:ℝ)) = 0
  rw [← AddCircle.coe_nsmul]
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨k,?_⟩
  rw [Int.smul_one_eq_cast,nsmul_eq_mul]
  exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')).symm.trans (mul_comm _ _)

theorem actualBookRationalClock_eq_one (k : ℤ) (m : ℕ) :
    actualBookRationalClock k m = 1 ↔ ∃ j : ℤ, (j:ℝ) = (k:ℝ)/(m:ℝ) := by
  change ((((k:ℝ)/(m:ℝ)) : ℝ) : AddCircle (1:ℝ)) = 0 ↔ _
  simpa only [Int.smul_one_eq_cast] using
    (AddCircle.coe_eq_zero_iff (1:ℝ) (x:=(k:ℝ)/(m:ℝ)))

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "G" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "C" => ActualBookUnitCircle

def actualBookRationalPhase (z : Fin n → ℤ) (k : ℤ) (m : ℕ) : G :=
  actualBookUnitCircleAlong z (actualBookRationalClock k m)

def actualBookRationalOrbitMap (z : Fin n → ℤ) (k : ℤ) (m : ℕ) (p : M) : M :=
  actualBookRationalPhase z k m • p

theorem actualBookRationalOrbitMap_iterate (z : Fin n → ℤ) (k : ℤ) (m : ℕ) (hm : 0 < m) :
    (actualBookRationalOrbitMap (M:=M) z k m)^[m] = id := by
  let g := actualBookRationalPhase z k m
  let F := actualBookRationalOrbitMap (M:=M) z k m
  have hG : g^m=1 := by
    change (actualBookUnitCircleAlong z (actualBookRationalClock k m))^m = 1
    rw [← map_pow,actualBookRationalClock_pow k m hm,map_one]
  have h (j : ℕ) (p : M) : (F^[j]) p = (g^j) • p := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change g • ((F^[j]) p) = (g^(j+1)) • p
      rw [ih,pow_succ',mul_smul]
  funext p
  exact (h m p).trans (by simp only [hG,one_smul,id_eq])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
local instance : ChartedSpace D G := actualBookUnitTorusChartedSpace n

theorem actualBookRationalOrbitMap_contMDiff (z : Fin n → ℤ) (k : ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : G × M ↦ gp.1 • gp.2)) :
    ContMDiff I I ∞ (actualBookRationalOrbitMap (M:=M) z k m) := by
  have h : ContMDiff I (ModelWithCorners.prod IT I) ∞
      (fun p : M ↦ (actualBookRationalPhase z k m,p)) :=
    contMDiff_const.prodMk contMDiff_id
  exact hAct.comp h

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [CompleteSpace E]
  [T2Space M] [PreconnectedSpace M]

/-- In the actual effective original action, a primitive rational
phase fixing p has identity native spatial jet exactly for integer
return times. This is the finite-order detection consequence of the
full cyclic fixed-window construction, not all-phase faithfulness. -/
theorem actualBookPrimitiveRational_fixed_identity_jet_iff_return
    (z c : Fin n → ℤ) (hprim : c ⬝ᵥ z = 1)
    (k : ℤ) (m : ℕ) (hm : 0 < m) (p : M)
    (hp : actualBookRationalOrbitMap z k m p = p)
    (hAct : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : G × M ↦ gp.1 • gp.2))
    (hEff : ∀ g : G, (∀ q : M, g • q = q) → g = 1) :
    nativeCyclicJet (E:=E) (actualBookRationalOrbitMap z k m) p = 1 ↔
      ∃ j : ℤ, (j:ℝ) = (k:ℝ)/(m:ℝ) := by
  refine ⟨?_,?_⟩
  · intro hA
    have he := nativeCyclic_eq_id_of_identity_jet_via_actual_windows
      (actualBookRationalOrbitMap z k m) (actualBookRationalOrbitMap_contMDiff z k m hAct)
      m hm (actualBookRationalOrbitMap_iterate z k m hm) p hp hA
    have hphase : actualBookRationalPhase z k m = 1 :=
      hEff _ (fun q ↦ congrFun he q)
    have hι := (actualBookUnitCircleAlong_isClosedEmbedding z c hprim).injective
    have hclock : actualBookRationalClock k m = 1 :=
      hι (hphase.trans (map_one (actualBookUnitCircleAlong z)).symm)
    exact (actualBookRationalClock_eq_one k m).mp hclock
  · intro h
    have hclock := (actualBookRationalClock_eq_one k m).mpr h
    have hg : actualBookRationalPhase z k m = 1 := by
      unfold actualBookRationalPhase
      rw [hclock,map_one]
    have he : actualBookRationalOrbitMap (M:=M) z k m = id := by
      funext q
      change actualBookRationalPhase z k m • q = q
      rw [hg,one_smul]
    rw [he]
    exact (hasMFDerivAt_id («I»:=I) p).mfderiv

#print axioms actualBookRationalClock_pow
#print axioms actualBookRationalOrbitMap_iterate
#print axioms actualBookRationalOrbitMap_contMDiff
#print axioms actualBookPrimitiveRational_fixed_identity_jet_iff_return
end CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
