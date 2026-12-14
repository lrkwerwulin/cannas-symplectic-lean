import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The actual tangent map of a smooth parametrized family
in the spatial direction, on the **entire original tangent bundle**
and with the true moving target point. The parameter direction has
zero velocity. Neither the spatial base point nor its image is fixed. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {P D E F M N : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace P] [ChartedSpace D P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IP" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "TM" => TangentBundle IM M
local notation "TN" => TangentBundle IN N
local notation "TP" => TangentBundle IP P

/-- Actual insertion of (0,v) at the moving base (p,m) via
the genuine tangent bundle product equivalence. -/
def actualParametricTangentZeroInsertion (q : P×TM) : TangentBundle ((IP).prod IM) (P×M) :=
  (equivTangentBundleProd IP P IM M).symm (Bundle.zeroSection D (TangentSpace IP) q.1,q.2)

def actualParametricNativeTangentMap (φ : P×M→N) (q : P×TM) : TN :=
  tangentMap ((IP).prod IM) IN φ (actualParametricTangentZeroInsertion (D:=D) q)

theorem actual_parametricNativeTangentMap_apply
    (φ : P×M→N) (hφ : ContMDiff ((IP).prod IM) IN ∞ φ) (g : P) (m : M) (v : E) :
    actualParametricNativeTangentMap (D:=D) (E:=E) (F:=F) φ (g,⟨m,v⟩) =
      (⟨φ (g,m),(mfderiv IM IN (fun x : M ↦ φ (g,x)) m : E→L[ℝ]F) v⟩ : TN) := by
  let i : M→P×M := fun x ↦ (g,x)
  have hi : ContMDiff IM ((IP).prod IM) ∞ i := contMDiff_const.prodMk contMDiff_id
  have hc := mfderiv_comp m (hφ.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  change (mfderiv IM IN (φ ∘ i) m : E→L[ℝ]F) =
    (mfderiv ((IP).prod IM) IN φ (g,m) : (D×E)→L[ℝ]F).comp (mfderiv IM ((IP).prod IM) i m) at hc
  rw [show (mfderiv IM ((IP).prod IM) i m : E→L[ℝ](D×E)) = ContinuousLinearMap.inr ℝ D E
    from mfderiv_prod_right] at hc
  exact congrArg (fun w : F ↦ (⟨φ (g,m),w⟩ : TN)) (DFunLike.congr_fun hc v).symm

variable [IsManifold 𝓘(ℝ,D) ∞ P] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem actual_parametricTangentZeroInsertion_contMDiff :
    ContMDiff ((IP).prod (IM).tangent) ((IP).prod IM).tangent ∞
      (actualParametricTangentZeroInsertion (D:=D) (E:=E) (M:=M) (P:=P)) := by
  have hz : ContMDiff ((IP).prod (IM).tangent) (IP).tangent ∞
      (fun q : P×TM ↦ (Bundle.zeroSection D (TangentSpace IP) q.1 : TP)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace IP)).comp contMDiff_fst
  have hprod : ContMDiff ((IP).tangent.prod (IM).tangent) ((IP).prod IM).tangent ∞
      (equivTangentBundleProd IP P IM M).symm :=
    contMDiff_equivTangentBundleProd_symm (I:=IP) (I':=IM) (M:=P) (M':=M)
  exact hprod.comp (hz.prodMk contMDiff_snd)

/-- True joint smoothness on parameter times the original tangent
total space, with the spatial base and vector both varying. -/
theorem actual_parametricNativeTangentMap_contMDiff
    (φ : P×M→N) (hφ : ContMDiff ((IP).prod IM) IN ∞ φ) :
    ContMDiff ((IP).prod (IM).tangent) (IN).tangent ∞
      (actualParametricNativeTangentMap (D:=D) (E:=E) (F:=F) φ) :=
  (hφ.contMDiff_tangentMap (by simp)).comp (actual_parametricTangentZeroInsertion_contMDiff (D:=D) (E:=E) (P:=P) (M:=M))

#print axioms actual_parametricNativeTangentMap_apply
#print axioms actual_parametricNativeTangentMap_contMDiff
end CannasHarness.Smooth.Ch30ActualMarkedBundles
