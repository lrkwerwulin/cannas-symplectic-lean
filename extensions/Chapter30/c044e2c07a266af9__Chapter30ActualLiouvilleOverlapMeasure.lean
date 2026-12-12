import CannasHarness.Chapter30ActualLiouvilleArcJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-! Actual measure transformation for the original bundled
LiouvilleMeasure. This rebuilds the missing narrow executable
route, not the previous large wedge or polynomial machinery. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
noncomputable section
open Set MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M]
local notation "V" => RealCoordinates (2*n)
local notation "IV" => 𝓘(ℝ,V)

/-- Every measurable part of an actual ordinary chart overlap
has the genuine pulled-back Liouville density. The additional
map is only required to be locally smooth and injective where
used, with no assumption on the new chart measure. -/
theorem actual_book_liouville_overlap_measure
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w)
    (p : M) (e : V→M) (U : Set V) (hU : MeasurableSet U)
    (he : ∀ y∈U, ContMDiffAt IV IV ∞ e y) (hI : InjOn e U)
    (hU' : U⊆e ⁻¹' (chartAt V p).source) :
    η.measure (e '' U)=∫⁻ y in U, ENNReal.ofReal (bookLiouvilleOnActualChart w e y) ∂volume := by
  let c := chartAt V p
  let t : V→V := c∘e
  have hc : ContMDiffOn IV IV ∞ c c.source := contMDiffOn_chart
  have hT (y : V) (hy : y∈U) : HasFDerivWithinAt t (fderiv ℝ t y) U y := by
    have h := (hc.contMDiffAt (c.open_source.mem_nhds (hU' hy))).comp y (he y hy)
    exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hInject : InjOn t U := fun x hx y hy q =>
    hI hx hy (c.injOn (hU' hx) (hU' hy) q)
  have hr : t '' U⊆c.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.map_source (hU' hy)
  have hImage : c.symm '' (t '' U)=e '' U := by
    ext q
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,(c.left_inv (hU' hy)).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨t y,⟨y,hy,rfl⟩,c.left_inv (hU' hy)⟩
  have hMeas : MeasurableSet (t '' U) := measurable_image_of_fderivWithin hU hT hInject
  rw [←hImage,η.local_density p (t '' U) hMeas hr,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hT hInject]
  apply setLIntegral_congr_fun hU
  intro y hy
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ t y).toLinearMap| *
    ENNReal.ofReal (liouvilleDensity (n:=n) w p (t y)) =
    ENNReal.ofReal (bookLiouvilleOnActualChart w e y)
  rw [actual_book_liouville_coordinate_jacobian w p e y (he y hy) (hU' hy),
    ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

/-- In particular the genuine structure's measure on a local
overlap vanishes whenever its actual Euclidean source chart
set is Lebesgue null. -/
theorem actual_book_liouville_overlap_null
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w)
    (p : M) (e : V→M) (U : Set V) (hU : MeasurableSet U)
    (he : ∀ y∈U, ContMDiffAt IV IV ∞ e y) (hI : InjOn e U)
    (hU' : U⊆e ⁻¹' (chartAt V p).source) (h₀ : (volume : Measure V) U=0) :
    η.measure (e '' U)=0 := by
  rw [actual_book_liouville_overlap_measure w η p e U hU he hI hU',
    Measure.restrict_eq_zero.mpr h₀,lintegral_zero_measure]

#print axioms actual_book_liouville_overlap_measure
#print axioms actual_book_liouville_overlap_null
end CannasHarness.Smooth.Ch30BookCircle
