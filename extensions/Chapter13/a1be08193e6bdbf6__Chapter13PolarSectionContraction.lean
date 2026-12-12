import CannasHarness.Chapter13PolarSectionCoordinates
import Mathlib.Topology.Homotopy.Basic

/-! # Exact Cannas §13.1 contractibility of the genuine compatible section space
Print p74/PDF82 b003,b006. This reproof uses canonical polar interpolation,
not the unavailable historical Cayley providers. Its topology is exactly
the archived compact-open topology of actual smooth sections into the
literal compatible tangent-endomorphism total space. All homotopy values
remain original globally smooth compatible almost complex structures.
Historical acceptance is preserved; no new numbered credit is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch13PolarSectionContraction
open Ch13Sections Ch12CompatiblePolarRetraction Ch12CompatibleSmoothPath
  Ch13AlmostSymplecticComplete Ch13AlmostSymplecticNativeFiber Ch13PolarSectionCoordinates
  Ch13PolarOperatorRoot Ch13FixedPolar Ch13VariableMetricPolar Ch13NativeMetricOperator
  Ch13AlmostSymplecticCharts
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

/-- The original compatibility witness is a genuine smooth metric.
Its bilinear values are uniquely determined by J, so no continuity
of this arbitrary witness-selection function is used. -/
def inducedMetric (w : SymplecticForm E M) (J : Ch13CompatibleSections w) :
    SmoothRiemannianMetric E M := Classical.choose J.property

omit [T2Space M] in
theorem inducedMetric_pair (w : SymplecticForm E M) (J : Ch13CompatibleSections w)
    (q : M) (u v : TangentSpace IE q) :
    ((inducedMetric w J).metric q).bilinear u v = Form.eval₂ w.form q u (J.val.endomorphism q v) :=
  Classical.choose_spec J.property q u v

/-- The contraction remains in the actual smooth compatible carrier. -/
def sectionPolarContraction (w : SymplecticForm E M) (A : Ch13CompatibleSections w)
    (z : unitInterval × Ch13CompatibleSections w) : Ch13CompatibleSections w :=
  ⟨polarPath w.form w.isSymplectic.1 w.isSymplectic.2.2 (inducedMetric w z.2) (inducedMetric w A) z.1,
    nativePolarComplex_compatible w.form w.isSymplectic.1 w.isSymplectic.2.2
      (metricAt (inducedMetric w z.2) (inducedMetric w A) z.1)⟩

theorem sectionPolarContraction_zero (w : SymplecticForm E M) (A B : Ch13CompatibleSections w) :
    sectionPolarContraction w A (0,B) = B := by
  apply Subtype.ext
  apply nativePolarComplex_of_compatible w.form w.isSymplectic.1 w.isSymplectic.2.2 B.val
  intro q u v
  change ((metricAt (inducedMetric w B) (inducedMetric w A) (0 : ℝ)).metric q).bilinear u v = _
  rw [metricAt_apply (inducedMetric w B) (inducedMetric w A)
    (show (0 : ℝ) ∈ timeInterval from ⟨le_rfl,zero_le_one⟩)]
  simpa only [sub_zero,one_mul,zero_mul,add_zero] using inducedMetric_pair w B q u v

theorem sectionPolarContraction_one (w : SymplecticForm E M) (A B : Ch13CompatibleSections w) :
    sectionPolarContraction w A (1,B) = A := by
  apply Subtype.ext
  apply nativePolarComplex_of_compatible w.form w.isSymplectic.1 w.isSymplectic.2.2 A.val
  intro q u v
  change ((metricAt (inducedMetric w B) (inducedMetric w A) (1 : ℝ)).metric q).bilinear u v = _
  rw [metricAt_apply (inducedMetric w B) (inducedMetric w A)
    (show (1 : ℝ) ∈ timeInterval from ⟨zero_le_one,le_rfl⟩)]
  simpa only [sub_self,zero_mul,one_mul,zero_add] using inducedMetric_pair w A q u v

theorem sectionPolarContraction_fixed (w : SymplecticForm E M)
    (A : Ch13CompatibleSections w) (t : unitInterval) : sectionPolarContraction w A (t,A) = A := by
  apply Subtype.ext
  apply nativePolarComplex_of_compatible w.form w.isSymplectic.1 w.isSymplectic.2.2 A.val
  intro q u v
  rw [metricAt_apply (inducedMetric w A) (inducedMetric w A) t.property,
    inducedMetric_pair w A q u v]
  ring

/-- The metric operator in the fixed Euclidean chart. The actual form
operator W, both endpoint endomorphisms, and time are allowed to vary. -/
def polarSectionMetric (t : ℝ) (W : Op (Hilbert E)) (A B : E →L[ℝ] E) : Op (Hilbert E) :=
  (1-t) • pairMetric W (hilbertEnd B) + t • pairMetric W (hilbertEnd A)

def polarSectionModel (t : ℝ) (W : Op (Hilbert E)) (A B : E →L[ℝ] E) : E →L[ℝ] E :=
  let L := modelEquiv (E := E)
  L.symm.toContinuousLinearMap.comp
    ((metricPolarJ (polarSectionMetric t W A B) W).comp L.toContinuousLinearMap)

omit [T2Space M] in
/-- The arbitrarily selected native compatible metrics have exactly
this continuously varying operator. Their selection itself is irrelevant. -/
theorem polarSectionMetric_eq_chartG (w : SymplecticForm E M)
    (A : Ch13CompatibleSections w) (z : unitInterval × Ch13CompatibleSections w)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    polarSectionMetric z.1 (chartW w.form p y)
      (TangentEndomorphism.inChart A.val.endomorphism p y)
      (TangentEndomorphism.inChart z.2.val.endomorphism p y) =
      chartG (metricAt (inducedMetric w z.2) (inducedMetric w A) z.1) p y := by
  rw [chartG_metricAt (inducedMetric w z.2) (inducedMetric w A) p z.1.property y]
  unfold affineChartG polarSectionMetric
  rw [chartG_of_compatible w.form z.2.val (inducedMetric w z.2) (inducedMetric_pair w z.2) p y hy,
    chartG_of_compatible w.form A.val (inducedMetric w A) (inducedMetric_pair w A) p y hy]

theorem sectionPolarContraction_inChart (w : SymplecticForm E M)
    (A : Ch13CompatibleSections w) (z : unitInterval × Ch13CompatibleSections w)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    TangentEndomorphism.inChart (sectionPolarContraction w A z).val.endomorphism p y =
      polarSectionModel z.1 (chartW w.form p y)
        (TangentEndomorphism.inChart A.val.endomorphism p y)
        (TangentEndomorphism.inChart z.2.val.endomorphism p y) := by
  change TangentEndomorphism.inChart
    (nativePolarJ w.form (metricAt (inducedMetric w z.2) (inducedMetric w A) z.1)) p y = _
  rw [nativePolarJ_inChart w.form w.isSymplectic.2.2
    (metricAt (inducedMetric w z.2) (inducedMetric w A) z.1) p y hy]
  unfold chartPolarModel polarSectionModel
  rw [← polarSectionMetric_eq_chartG w A z p y hy]

theorem sectionPolarContraction_inCoordinates (w : SymplecticForm E M)
    (A : Ch13CompatibleSections w) (z : unitInterval × Ch13CompatibleSections w)
    (p q : M) (hq : q ∈ (chartAt E p).source) :
    endCoord p q ((sectionPolarContraction w A z).val.endomorphism q) =
      polarSectionModel z.1 (chartW w.form p (chartAt E p q))
        (endCoord p q (A.val.endomorphism q)) (endCoord p q (z.2.val.endomorphism q)) := by
  rw [endCoord_eq_inChart (sectionPolarContraction w A z).val.endomorphism p q hq,
    sectionPolarContraction_inChart w A z p (chartAt E p q) ((chartAt E p).map_source hq),
    endCoord_eq_inChart A.val.endomorphism p q hq,
    endCoord_eq_inChart z.2.val.endomorphism p q hq]

/-- Joint continuity as an actual total tangent-endomorphism section,
with time, the compatible smooth structure and the base point varying. -/
theorem sectionPolarContraction_jointTotal (w : SymplecticForm E M) (A : Ch13CompatibleSections w) :
    letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
    Continuous (fun z : (unitInterval × Ch13CompatibleSections w) × M =>
      tangentEndSection (sectionPolarContraction w A z.1).val z.2) := by
  let S := Ch13CompatibleSections w
  letI : TopologicalSpace S := ch13CompatibleSectionsTopology w
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H := E) (M := M)
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := (unitInterval × S) × M
  let F (z : P) : TangentEndBundle E M := tangentEndSection (sectionPolarContraction w A z.1).val z.2
  let evalEnd (z : S × M) : TangentEndBundle E M := (ch13ContinuousSection w z.1 z.2).val
  have hSec : Continuous (ch13ContinuousSection w) := continuous_induced_dom
  have hEvalSub : Continuous (fun z : S × M => ch13ContinuousSection w z.1 z.2) :=
    continuous_eval.comp (hSec.prodMap continuous_id)
  have hEvalEnd : Continuous evalEnd := hEvalSub.subtype_val
  let X₀ (z : P) : TangentEndBundle E M := evalEnd (A,z.2)
  let X₁ (z : P) : TangentEndBundle E M := evalEnd (z.1.2,z.2)
  have hX₀ : Continuous X₀ := hEvalEnd.comp (continuous_const.prodMk continuous_snd)
  have hX₁ : Continuous X₁ := hEvalEnd.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let t (z : P) : ℝ := z.1.1
  have ht : Continuous t := (continuous_fst.comp continuous_fst).subtype_val
  change Continuous F
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := x.2
  let e := chartAt E a
  let T₀ (z : P) := endCoord a z.2 (A.val.endomorphism z.2)
  let T₁ (z : P) := endCoord a z.2 (z.1.2.val.endomorphism z.2)
  have hT₀ : ContinuousAt T₀ x := ((continuousAt_hom_bundle (RingHom.id ℝ) X₀).mp hX₀.continuousAt).2
  have hT₁ : ContinuousAt T₁ x := ((continuousAt_hom_bundle (RingHom.id ℝ) X₁).mp hX₁.continuousAt).2
  have hsa : a ∈ e.source := mem_chart_source E a
  have hq : ContinuousAt (Prod.snd : P → M) x := continuous_snd.continuousAt
  have hY : ContinuousAt (fun z : P => e z.2) x := ContinuousAt.comp (f := Prod.snd) (e.continuousAt hsa) hq
  let W (z : P) := chartW w.form a (e z.2)
  have hWa : ContinuousAt (chartW w.form a) (e a) :=
    ((chartW_smooth w.form w.isSymplectic.1 a).contDiffAt (e.open_target.mem_nhds (e.map_source hsa))).continuousAt
  have hW : ContinuousAt W x := ContinuousAt.comp (f := fun z : P => e z.2) hWa hY
  let G (z : P) := polarSectionMetric (t z) (W z) (T₀ z) (T₁ z)
  have hJ₀ : ContinuousAt (fun z : P => hilbertEnd (T₀ z)) x := ContinuousAt.comp (f := T₀) hilbertEnd_continuous.continuousAt hT₀
  have hJ₁ : ContinuousAt (fun z : P => hilbertEnd (T₁ z)) x := ContinuousAt.comp (f := T₁) hilbertEnd_continuous.continuousAt hT₁
  have hG₀ : ContinuousAt (fun z : P => pairMetric (W z) (hilbertEnd (T₀ z))) x :=
    ContinuousAt.comp (f := fun z : P => (W z,hilbertEnd (T₀ z))) pairMetric_continuous.continuousAt (hW.prodMk hJ₀)
  have hG₁ : ContinuousAt (fun z : P => pairMetric (W z) (hilbertEnd (T₁ z))) x :=
    ContinuousAt.comp (f := fun z : P => (W z,hilbertEnd (T₁ z))) pairMetric_continuous.continuousAt (hW.prodMk hJ₁)
  have hG : ContinuousAt G x := ((continuousAt_const.sub ht.continuousAt).smul hG₁).add
    (ht.continuousAt.smul hG₀)
  have hGood (z : P) (hz : z.2 ∈ e.source) :
      SymmetricPositive (G z) ∧ SkewOp (W z) ∧ Function.Injective (W z) := by
    have hzy : e z.2 ∈ e.target := e.map_source hz
    have hEq : G z = chartG (metricAt (inducedMetric w z.1.2) (inducedMetric w A) z.1.1) a (e z.2) := by
      change polarSectionMetric z.1.1 (chartW w.form a (e z.2))
        (endCoord a z.2 (A.val.endomorphism z.2)) (endCoord a z.2 (z.1.2.val.endomorphism z.2)) = _
      rw [endCoord_eq_inChart A.val.endomorphism a z.2 hz,
        endCoord_eq_inChart z.1.2.val.endomorphism a z.2 hz]
      exact polarSectionMetric_eq_chartG w A z.1 a (e z.2) hzy
    refine ⟨?_,chartW_skew_and_injective w.form w.isSymplectic.2.2 a hzy⟩
    rw [hEq]
    exact chartG_positive _ a hzy
  have hNear : ∀ᶠ z : P in 𝓝 x, z.2 ∈ e.source := hq.eventually_mem (e.open_source.mem_nhds hsa)
  have hRoot : ContinuousAt (fun z : P => metricPolarJ (G z) (W z)) x :=
    continuousAt_metricPolar (G := G) (W := W) (x := x) hG hW (hGood x hsa) (hNear.mono fun z hz => hGood z hz)
  let L := modelEquiv (E := E)
  have hC0 : ContinuousAt (fun z : P => L.symm.toContinuousLinearMap.comp
      ((metricPolarJ (G z) (W z)).comp L.toContinuousLinearMap)) x :=
    continuousAt_const.clm_comp (hRoot.clm_comp continuousAt_const)
  have hC : ContinuousAt (fun z : P => polarSectionModel (t z) (W z) (T₀ z) (T₁ z)) x := hC0
  refine (continuousAt_hom_bundle (RingHom.id ℝ) F).mpr ⟨hq,?_⟩
  apply hC.congr
  filter_upwards [hNear] with z hz
  exact (sectionPolarContraction_inCoordinates w A z.1 a z.2 hz).symm

/-- Continuity for exactly the archived compact-open topology on actual
smooth sections of the literal compatible total space. -/
theorem sectionPolarContraction_continuous (w : SymplecticForm E M) (A : Ch13CompatibleSections w) :
    letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
    Continuous (sectionPolarContraction w A) := by
  let S := Ch13CompatibleSections w
  letI : TopologicalSpace S := ch13CompatibleSectionsTopology w
  apply continuous_induced_rng.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (sectionPolarContraction_jointTotal w A).subtype_mk _

/-- An actual homotopy, not only a separate path for every input J. -/
def sectionPolarHomotopy (w : SymplecticForm E M) (A : Ch13CompatibleSections w) :
    letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
    ContinuousMap.Homotopy (ContinuousMap.id (Ch13CompatibleSections w)) (ContinuousMap.const _ A) := by
  letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
  exact { toFun := sectionPolarContraction w A
          continuous_toFun := sectionPolarContraction_continuous w A
          map_zero_left := sectionPolarContraction_zero w A
          map_one_left := sectionPolarContraction_one w A }

variable [SecondCountableTopology M]

/-- The space contracts strongly to one genuine compatible smooth
structure, which is proved to exist rather than supplied as a premise. -/
theorem sectionSpaceStrongContraction (w : SymplecticForm E M) :
    letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
    ∃ A : Ch13CompatibleSections w,
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id (Ch13CompatibleSections w))
        (ContinuousMap.const _ A), ∀ t : unitInterval, H (t,A) = A := by
  letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
  obtain ⟨J,hJ⟩ := almostSymplecticCompatibleExists w.form w.isAlmostSymplectic
  let A : Ch13CompatibleSections w := ⟨J,hJ⟩
  exact ⟨A,sectionPolarHomotopy w A,sectionPolarContraction_fixed w A⟩

/-- Exact pre-existing original §13.1 global section-space statement.
No contractibility, section, metric path or local triviality is assumed. -/
theorem sectionSpaceContractible (w : SymplecticForm E M) :
    ch13CompatibleSectionsContractibleStatement w := by
  letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
  obtain ⟨A,H,_⟩ := sectionSpaceStrongContraction w
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨A,⟨H⟩⟩

end CannasHarness.Smooth.Ch13PolarSectionContraction
