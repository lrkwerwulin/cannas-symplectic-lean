import CannasHarness.Chapter30ActualLiouvilleChartSeam

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle.RawAudit

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "V" => RealCoordinates (2*n)
local notation "IV" => 𝓘(ℝ,V)

/-- Start from the actual bundled Liouville measure, not a
chart-dependent candidate. The whole extra chart is allowed to
meet arbitrarily many of the original atlas charts. -/
theorem raw_true_whole_additional_chart_liouville_measure
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w) (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source)
    (U : Set V) (hU : MeasurableSet U) (hUs : U⊆e.source) :
    η.measure (e '' U) =
      ∫⁻ y in U, ENNReal.ofReal
        (Real.sqrt (Matrix.det (fun i j : Fin (2*n) =>
          Form.pullback e w.form y ![EuclideanSpace.single i (1:ℝ),EuclideanSpace.single j (1:ℝ)]))) ∂volume := by
  rw [actual_book_liouville_whole_chart_measure w η e he U hU hUs]
  apply lintegral_congr
  intro y
  let A : V [⋀^Fin 2]→L[ℝ] ℝ := Form.pullback e w.form y
  let K : Matrix (Fin (2*n)) (Fin (2*n)) ℝ := fun i j =>
    A ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]
  have hK : bookLiouvilleSkew (bookLiouvilleStandardBasis n) A=K := by
    ext i j
    simp [K,bookLiouvilleSkew,bookLiouvilleStandardBasis,EuclideanSpace.basisFun_apply]
  change ENNReal.ofReal (Real.sqrt (bookLiouvilleSkew (bookLiouvilleStandardBasis n) A).det)=
    ENNReal.ofReal (Real.sqrt K.det)
  rw [hK]

theorem raw_true_liouville_chart_hyperplane_is_null
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w) (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (L : V→L[ℝ] ℝ) (hL : L≠0) :
    η.measure (e '' {y | y∈e.source ∧ L y=1/2})=0 :=
  actual_book_liouville_chart_affine_seam_null w η e he L hL (1/2)

theorem raw_actual_chart_full_native_comap
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w) (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) :
    MeasurableEmbedding (fun x : e.source => e x) ∧
    Measure.comap (fun x : e.source => e x) η.measure =
      Measure.comap (Subtype.val : e.source→V)
        ((volume : Measure V).withDensity (fun y => ENNReal.ofReal (bookLiouvilleOnActualChart w e y))) :=
  ⟨book_liouville_chart_measurable_embedding e,actual_book_liouville_whole_chart_comap w η e he⟩

#print axioms raw_true_whole_additional_chart_liouville_measure
#print axioms raw_true_liouville_chart_hyperplane_is_null
#print axioms raw_actual_chart_full_native_comap
end CannasHarness.Smooth.Ch30BookCircle.RawAudit
