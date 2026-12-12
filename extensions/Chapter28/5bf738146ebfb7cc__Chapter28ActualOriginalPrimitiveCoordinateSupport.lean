import CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
import CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalPrimitiveCoordinateSupport
open Function Set Filter Topology Module BigOperators
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound


variable {I J K N M:Type} [Fintype I] [Fintype K] [DecidableEq I] [Fintype N]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
variable {H:Subgroup (N→Circle)} {χ:H≃*(I→Circle)} {φ:K→H→ₜ*Circle} {A:Matrix K I ℤ}

theorem actualOriginalPrimitiveMoment_eval
    (C:Basis (I⊕J) ℤ (N→ℤ)) (L:ActualIntegralSliceCharacterBasis χ φ A)
    (μ:M→Dɢ→L[ℝ]ℝ) (q:M) (u:K→ℝ) :
    actualOriginalActiveFaceMoment μ q (actualOriginalPrimitiveAmbientReal C L.realEquiv u)=
      ∑ k:K,u k*μ q (actualMarkedAmbientCircleVelocity C (L.primitive k)) := by
  classical
  let U := actualOriginalPrimitiveAmbientReal C L.realEquiv
  have hSum : U u=∑ k:K,u k • U (Pi.basisFun ℝ K k) := by
    calc
      U u=U (∑ k:K,u k • Pi.basisFun ℝ K k) := congrArg U (by
        simpa only [Pi.basisFun_repr] using ((Pi.basisFun ℝ K).sum_repr u).symm)
      _=_ := by simp only [map_sum,map_smul]
  let f : (N→ℝ)→L[ℝ]ℝ := actualOriginalActiveFaceMoment μ q
  have hE (k:K) : f (U (Pi.basisFun ℝ K k))=
      μ q (actualMarkedAmbientCircleVelocity C (L.primitive k)) := by
    have hCol : U (Pi.basisFun ℝ K k)=realIntegerLatticePoint
        (actualMarkedAmbientCocharacter C (L.primitive k)) :=
      @actualOriginalPrimitiveAmbientReal_unit I J K N inferInstance inferInstance inferInstance H χ φ A C L k
    have hv : f (realIntegerLatticePoint (actualMarkedAmbientCocharacter C (L.primitive k)))=
        μ q (actualMarkedAmbientCircleVelocity C (L.primitive k)) := rfl
    exact (congrArg (fun y:(N→ℝ)↦f y) hCol).trans hv
  change f (U u)=_
  calc
    f (U u)=f (∑ k:K,u k • U (Pi.basisFun ℝ K k)) := congrArg f hSum
    _=∑ k:K,f (u k • U (Pi.basisFun ℝ K k)) :=
      map_sum f (fun k:K↦u k • U (Pi.basisFun ℝ K k)) Finset.univ
    _=_ := Finset.sum_congr rfl (fun k _↦by
      rw [f.map_smul,smul_eq_mul,hE k])

private theorem finite_sum_support_sign
    (m:K→M→ℝ) (p:M) (u:K→ℝ)
    (hg:∀k:K,∀q:M,m k q≤m k p)
    (ha:∀k:K,∃q:M,m k q<m k p ∧ ∀j:K,j≠k→m j q=m j p) :
    (∀q:M,(∑ k:K,u k*m k q)≤∑ k:K,u k*m k p)↔∀k:K,0≤u k := by
  classical
  constructor
  · intro h k
    obtain ⟨q,hq,ho⟩ := ha k
    have hc : (∑ j:K,u j*(m j q-m j p))=
        (∑ j:K,u j*m j q)-(∑ j:K,u j*m j p) :=
      (Finset.sum_congr rfl (fun j _↦mul_sub (u j) (m j q) (m j p))).trans
        (Finset.sum_sub_distrib (s:=Finset.univ) (fun j:K↦u j*m j q) (fun j:K↦u j*m j p))
    have hp : (∑ j:K,u j*(m j q-m j p))≤0 := hc.symm ▸ sub_nonpos.mpr (h q)
    have he : (∑ j:K,u j*(m j q-m j p))=u k*(m k q-m k p) := by
      apply Finset.sum_eq_single k
      · intro j _ hj
        rw [ho j hj,sub_self,mul_zero]
      · exact fun hn↦False.elim (hn (Finset.mem_univ _))
    rw [he] at hp
    exact nonneg_of_mul_nonpos_left hp (sub_neg.mpr hq)
  · intro h q
    exact Finset.sum_le_sum (fun k _↦mul_le_mul_of_nonneg_left (hg k q) (h k))

/-- A negative phase coefficient is detected by an actual original
point on only its own decreasing primitive moment axis. The reverse
uses each previously verified global primitive inequality, not a
global extremum theorem for an unrelated circle. -/
theorem actualOriginalPrimitiveRealSupport_iff_nonnegative
    (C:Basis (I⊕J) ℤ (N→ℤ)) (L:ActualIntegralSliceCharacterBasis χ φ A)
    (μ:M→Dɢ→L[ℝ]ℝ) (p:M) (u:K→ℝ)
    (hGlobal:∀k:K,∀q:M,μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))≤
      μ p (actualMarkedAmbientCircleVelocity C (L.primitive k)))
    (hAxis:∀k:K,∃q:M,μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))<
      μ p (actualMarkedAmbientCircleVelocity C (L.primitive k)) ∧
      ∀j:K,j≠k→μ q (actualMarkedAmbientCircleVelocity C (L.primitive j))=
        μ p (actualMarkedAmbientCircleVelocity C (L.primitive j))) :
    (∀q:M,actualOriginalActiveFaceMoment μ q (actualOriginalPrimitiveAmbientReal C L.realEquiv u)≤
      actualOriginalActiveFaceMoment μ p (actualOriginalPrimitiveAmbientReal C L.realEquiv u)) ↔
      ∀k:K,0≤u k := by
  let m (k:K) (q:M) := μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))
  let U := actualOriginalPrimitiveAmbientReal C L.realEquiv
  let f (q:M) := actualOriginalActiveFaceMoment μ q (U u)
  have hEval (q:M) : f q=∑ k:K,u k*m k q :=
    actualOriginalPrimitiveMoment_eval (H:=H) (χ:=χ) (φ:=φ) (A:=A) C L μ q u
  have hForm : (∀q:M,f q≤f p)↔(∀q:M,(∑ k:K,u k*m k q)≤∑ k:K,u k*m k p) := by
    constructor
    · intro h q
      exact (hEval q).symm.le.trans ((h q).trans (hEval p).le)
    · intro h q
      exact (hEval q).le.trans ((h q).trans (hEval p).symm.le)
  exact hForm.trans (finite_sum_support_sign m p u hGlobal hAxis)

#print axioms actualOriginalPrimitiveMoment_eval
#print axioms actualOriginalPrimitiveRealSupport_iff_nonnegative
end CannasHarness.Chapter28ActualOriginalPrimitiveCoordinateSupport
