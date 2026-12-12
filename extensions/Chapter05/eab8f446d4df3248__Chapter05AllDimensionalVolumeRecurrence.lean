import CannasHarness.Chapter05NativeManifoldVolume
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Cannas §5.3's higher-dimensional volume remark. The invariant
measure is obtained from the actual smooth volume form, and the
input is geometric volume preservation, not measure preservation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2350000
noncomputable section
open Set Function Filter Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch05VolumeRecurrence

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,Eu n) ∞ M] [LindelofSpace M]
local notation "V" => Eu n
local notation "IV" => 𝓘(ℝ,V)

theorem native_volume_measure_preserving (w : NativeVolumeDensity n M)
    (f : M ≃ₘ⟮IV,IV⟯ M) (hPres : PreservesVolumeDensity w f) :
    MeasurePreserving f (nativeVolumeMeasure w) (nativeVolumeMeasure w) := by
  let μ := nativeVolumeMeasure w
  have hfM := f.continuous.measurable
  refine ⟨hfM,?_⟩
  change μ.map f=μ
  apply measure_unique_by_native_volume_charts w _ (nativeVolumeMeasure_compatible w)
  intro q A hA hq
  letI : Nonempty M := ⟨q⟩
  obtain ⟨p,hp⟩ := native_countable_chart_cover (n:=n) (M:=M)
  let U : ℕ→Set M := fun j => (chartAt V (p j)).source
  let D := disjointed U
  let B := (f : M→M) ⁻¹' A
  let C : ℕ→Set M := fun j => f '' (B∩D j)
  have hU (j : ℕ) : MeasurableSet (U j) := (chartAt V (p j)).open_source.measurableSet
  have hB : MeasurableSet B := hfM hA
  have hBD (j : ℕ) : MeasurableSet (B∩D j) := hB.inter (MeasurableSet.disjointed hU j)
  have hCM (j : ℕ) : MeasurableSet (C j) :=
    f.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (hBD j)
  have hCu : (⋃ j,C j)=A := by
    unfold C
    rw [← image_iUnion,← inter_iUnion,iUnion_disjointed,hp,inter_univ]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hz
      refine ⟨f.symm z,?_,f.apply_symm_apply z⟩
      change f (f.symm z)∈A
      rwa [f.apply_symm_apply]
  have hCd : Pairwise (Disjoint on C) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    have hYX : y=x := f.injective hxy
    exact (Set.disjoint_left.mp (disjoint_disjointed U hij)) hx.2 (hYX ▸ hy.2)
  have hCq (j : ℕ) : C j⊆(chartAt V q).source := by
    rintro _ ⟨x,hx,rfl⟩
    exact hq hx.1
  have hDp (j : ℕ) : B∩D j⊆(chartAt V (p j)).source :=
    inter_subset_right.trans (disjointed_le U j)
  have hSumC : μ A=∑' j,μ (C j) :=
    (congrArg μ hCu.symm).trans (measure_iUnion hCd hCM)
  rw [Measure.map_apply hfM hA,← nativeVolumeMeasure_compatible w q A hA hq]
  change μ B=μ A
  rw [measure_split_disjointed_univ μ hU hp B hB,hSumC]
  apply tsum_congr
  intro j
  calc
    μ (B∩D j)=localChartVolume w (p j) (B∩D j) :=
      nativeVolumeMeasure_compatible w (p j) _ (hBD j) (hDp j)
    _=localChartVolume w q (C j) :=
      native_volume_diffeomorphism_chart_measure w f hPres (p j) q _ (hBD j) (hDp j) (hCq j)
    _=μ (C j) := (nativeVolumeMeasure_compatible w q _ (hCM j) (hCq j)).symm

/-- Exact neighborhood and quantifier order of the book's higher-dimensional
remark: the returning point belongs to the specified neighborhood and
need not be its center. All dimensions are allowed. -/
theorem native_finite_volume_neighborhood_recurrence (w : NativeVolumeDensity n M)
    (f : M ≃ₘ⟮IV,IV⟯ M) (hPres : PreservesVolumeDensity w f)
    (hFinite : nativeVolumeMeasure w univ<⊤) (p : M) (B : Set M) (hB : B∈𝓝 p) :
    ∃ q∈B,∃ N : ℕ,0<N ∧ (f : M→M)^[N] q∈B := by
  letI : IsFiniteMeasure (nativeVolumeMeasure w) := ⟨hFinite⟩
  obtain ⟨O,hOB,hO,hpO⟩ := mem_nhds_iff.mp hB
  have hPos := nativeVolumeMeasure_pos_open w hO ⟨p,hpO⟩
  obtain ⟨q,hq,N,hN,hret⟩ :=
    (native_volume_measure_preserving w f hPres).exists_mem_iterate_mem
      hO.measurableSet.nullMeasurableSet hPos.ne'
  exact ⟨q,hOB hq,N,Nat.pos_of_ne_zero hN,hOB hret⟩

theorem native_finite_signed_volume_neighborhood_recurrence (w : NativeVolumeDensity n M)
    (f : M ≃ₘ⟮IV,IV⟯ M) (hPres : Form.pullback f w.representative=w.representative)
    (hFinite : nativeVolumeMeasure w univ<⊤) (p : M) (B : Set M) (hB : B∈𝓝 p) :
    ∃ q∈B,∃ N : ℕ,0<N ∧ (f : M→M)^[N] q∈B :=
  native_finite_volume_neighborhood_recurrence w f
    (preservesVolumeDensity_of_signed w f hPres) hFinite p B hB

#print axioms native_volume_measure_preserving
#print axioms native_finite_volume_neighborhood_recurrence
#print axioms native_finite_signed_volume_neighborhood_recurrence
end CannasHarness.Smooth.Ch05VolumeRecurrence
