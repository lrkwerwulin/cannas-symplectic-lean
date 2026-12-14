import CannasHarness.Chapter30ActualOriginalFlowLayerCanonicalChern
import CannasHarness.Chapter27NativeCriticalFixedCircle
import CannasHarness.Chapter30ActualPhaseProjectionEverywhereRegular

/-! In the actual original rank-one stock action freeness at a point
implies regularity of the actual native moment map there. A single
nonzero kernel vector of the actual orbit derivative would kill
all marked Lie directions, hence fix the point under the entire
actual connected circle, contradicting freeness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas
open Ch27GeneralConvexity Ch30IndependentUpstairsDensity
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K]
local notation "G" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ID" => 𝓘(ℝ,D)
local instance actualNativeFreePointCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K

omit [Fintype K] in
/-- The literal period-one diagonal circle fills the actual stock
product when there is exactly one marked coordinate. -/
theorem actual_original_rank_one_stock_torus_preconnected : PreconnectedSpace G := by
  let f (s : ℝ) : G := fun _=>actualBookCircleExp s
  have hsurj : Surjective f := by
    intro g
    obtain ⟨s,hs⟩ := actual_book_circle_exp_surjective (g default)
    exact ⟨s,funext fun j=>hs.trans (congrArg g (Subsingleton.elim default j))⟩
  have hf : Continuous f := continuous_pi (fun _=>actual_book_circle_exp_smooth.continuous)
  exact preconnectedSpace_iff_univ.mpr (hsurj.range_eq ▸ isPreconnected_range hf)

variable {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)

theorem actual_rank_one_original_free_orbit_jet_injective
    (ψ : SmoothAction D G ES M) (p : M) (hFree : ψ.stabilizer p=⊥) :
    Injective (mfderiv ID IS (fun g : G=>ψ.action g p) (1:G) : D→L[ℝ]ES) := by
  letI : LieGroup ID ∞ G := standardCircleProductLieGroup K
  letI : PreconnectedSpace G := actual_original_rank_one_stock_torus_preconnected (K:=K)
  let J : D→L[ℝ]ES := mfderiv ID IS (fun g : G=>ψ.action g p) 1
  let e := actualRankOneMarkedRealLinearEquiv (I:=K)
  change Injective J
  intro u v huv
  by_contra hn
  let x := u-v
  have hx : x≠0 := fun h=>hn (sub_eq_zero.mp h)
  have hjx : J x=0 := by change J (u-v)=0; rw [map_sub,huv,sub_self]
  have hEx : e x≠0 := fun h=>hx (e.injective (h.trans e.map_zero.symm))
  have hz (y : D) : ψ.fundamental y p=0 := by
    have hy : y=(e y/e x) • x := by
      apply e.injective
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hEx]
    change J y=0
    rw [hy,map_smul,hjx,smul_zero]
  have hFix := fixed_of_all_fundamental_zero ψ p hz
  let g : G := fun _=> (-1:Circle)
  have hg : g≠1 := by
    intro he
    have hC := congrArg (fun a : G=>(a default : ℂ)) he
    change (-1:ℂ)=1 at hC
    norm_num at hC
  have hg' : g∈ψ.stabilizer p := hFix g
  exact hg (Subgroup.mem_bot.mp (hFree ▸ hg'))

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ)

include hμ in
theorem actual_rank_one_original_free_point_moment_regular
    (p : M) (hFree : ψ.stabilizer p=⊥) :
    Surjective (mfderiv IS 𝓘(ℝ,TD) μ p : ES→L[ℝ]TD) :=
  actual_original_injective_orbit_jet_moment_surjective ψ w μ hμ p
    (actual_rank_one_original_free_orbit_jet_injective ψ p hFree)

include hμ in
theorem actual_rank_one_original_free_reference_moment_regular (c : TD)
    (hFree : ∀ p : ActualNativeFixedLevel μ c,ψ.stabilizer p.val=⊥)
    (p : ActualNativeFixedLevel μ c) : Surjective (mfderiv IS 𝓘(ℝ,TD) μ p.val : ES→L[ℝ]TD) :=
  actual_rank_one_original_free_point_moment_regular hμ p.val (hFree p)

#print axioms actual_original_rank_one_stock_torus_preconnected
#print axioms actual_rank_one_original_free_orbit_jet_injective
#print axioms actual_rank_one_original_free_point_moment_regular
#print axioms actual_rank_one_original_free_reference_moment_regular
end CannasHarness.Smooth.Ch30ActualBasicBand
