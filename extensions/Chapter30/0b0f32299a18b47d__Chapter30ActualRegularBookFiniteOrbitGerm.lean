import CannasHarness.Chapter30ActualFiniteOrbitProductGerm
import CannasHarness.CodexAIGCMomentMaps
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The original regular Hamiltonian condition, not an assumed
orbit immersion, supplies the needed injective orbit jet. The
separating real dual determines the infinitesimal orbit direction
from the genuine signed native moment equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30FiniteStabilizerChart

variable {G D E M : Type*} [CommGroup G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

/-- Use the literal original action, not a comparison action. -/
@[reducible]
def actualBookRegularAction (ψ : SmoothAction D G E M) : MulAction G M where
  smul := ψ.action
  one_smul := ψ.one
  mul_smul := ψ.mul

theorem actual_book_regular_action_stabilizer (ψ : SmoothAction D G E M) (p : M) :
    @MulAction.stabilizer G M _ (actualBookRegularAction ψ) p=ψ.stabilizer p := rfl

@[reducible]
def actualBookRegularStabilizerFintype (ψ : SmoothAction D G E M) (p : M)
    [h : Fintype (ψ.stabilizer p)] :
    Fintype (@MulAction.stabilizer G M _ (actualBookRegularAction ψ) p) :=
  (actual_book_regular_action_stabilizer ψ p).symm ▸ h

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold ID ∞ G] in
theorem actual_book_regular_moment_has_injective_original_orbit_jet
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M)
    (hR : Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD)) :
    letI := actualBookRegularAction ψ
    Injective (actualNativeOrbitJet (G:=G) (D:=D) (E:=E) p) := by
  letI := actualBookRegularAction ψ
  let L : D→L[ℝ]E := actualNativeOrbitJet (G:=G) (D:=D) p
  let B : E→L[ℝ]TD := mfderiv IE Iμ μ p
  have hB : HasMFDerivAt IE Iμ μ p B := (hμ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have hL (X : D) (v : E) : B v X=Form.eval₂ w.form p (L X) v := by
    let Z : TD→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ X
    have hD : HasMFDerivAt IE 𝓘(ℝ,ℝ) (fun q : M=>μ q X) p (Z.comp B) :=
      Z.hasFDerivAt.hasMFDerivAt.comp p hB
    have he : (mfderiv IE 𝓘(ℝ,ℝ) (fun q : M=>μ q X) p : E→L[ℝ]ℝ)=Z.comp B := hD.mfderiv
    exact (DFunLike.congr_fun he v).symm.trans (hμ.hamiltonian X p v)
  intro X Y hXY
  have h0 : L (X-Y)=0 := by
    change L X=L Y at hXY
    rw [map_sub,hXY,sub_self]
  suffices h : X-Y=0 from sub_eq_zero.mp h
  by_contra h
  obtain ⟨c,hc⟩ := Module.Projective.exists_dual_ne_zero ℝ h
  let c₀ : TD := c.toContinuousLinearMap
  obtain ⟨v,hv⟩ := hR c₀
  have hv' : B v=c₀ := hv
  have h := hL (X-Y) v
  rw [h0,hv'] at h
  have hzero : Form.eval₂ w.form p 0 v=0 :=
    (w.form p).toAlternatingMap.map_coord_zero (0:Fin 2) rfl
  exact hc (h.trans hzero)

/-- Actual smooth orbit germ at any original regular point with the
original finite stabilizer. No orbit chart or injectivity is given. -/
theorem exists_actual_book_regular_finite_orbit_germ
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD)) :
    letI := actualBookRegularAction ψ
    ∃ (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p)
      (C : PartialDiffeomorph 𝓘(ℝ,D×A.normal) IE (G×A.slice) M ∞),
      ((1:G),A.origin)∈C.source ∧ EqOn A.orbitProduct C C.source := by
  letI := actualBookRegularAction ψ
  letI := actualBookRegularStabilizerFintype ψ p
  obtain ⟨A⟩ := exists_actual_finite_native_transverse_data p (ha:=ψ.smooth)
    (actual_book_regular_moment_has_injective_original_orbit_jet ψ w μ hμ p hR)
  obtain ⟨C,hC,hEq⟩ := A.exists_actual_native_finite_orbit_product_germ ψ.smooth
  exact ⟨A,C,hC,hEq⟩

#print axioms actual_book_regular_action_stabilizer
#print axioms actual_book_regular_moment_has_injective_original_orbit_jet
#print axioms exists_actual_book_regular_finite_orbit_germ
end CannasHarness.Smooth.Ch30FiniteStabilizerChart
