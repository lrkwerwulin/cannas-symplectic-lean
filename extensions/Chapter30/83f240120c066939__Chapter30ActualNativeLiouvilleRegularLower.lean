import CannasHarness.Chapter30ActualSubmersionHaarLower
import CannasHarness.Chapter30ActualLiteralLiouvilleSupport

/-! The lower bound is for the very Liouville measure of Definition
30.1, in the chart prescribed by that definition. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal Manifold
namespace CannasHarness.Smooth.Ch30RegularPositivity
open Ch30DirectRegularSource Ch30LiteralLiouville

variable {n : ℕ} {M F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "IF" => 𝓘(ℝ,F)

/-- The true pushforward of the original symplectic measure
dominates a fixed strictly positive multiple of target Haar on a
whole Borel window around the image of any regular source point.
Neither properness nor a group action is needed for this local law. -/
theorem actual_original_liouville_regular_source_uniform_lower
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (f : M → F) (hf : ContMDiff IE IF ∞ f) (p : M)
    (hp : p∈actualNativeRegularSource (E := ES) f)
    (ν : Measure F) [ν.IsAddHaarMeasure] :
    ∃ A : Set F, IsOpen A ∧ f p∈A ∧ A⊆range f ∧
      ∃ c : ℝ≥0∞, 0<c ∧ c<⊤ ∧
        ∀ N : Set F, MeasurableSet N → N⊆A →
          c * ν N≤duistermaatHeckmanMeasure η f N := by
  classical
  let φ := extChartAt IE p
  let b := chartAt ES p
  let z := φ p
  let g : ES → F := f ∘ φ.symm
  have hz : z∈φ.target := mem_extChartAt_target p
  have hEqT : φ.target=b.target := by
    simp only [φ,b,extChartAt_target,modelWithCornersSelf_coe_symm,preimage_id_eq,
      ModelWithCorners.range_eq_univ,inter_univ,id_eq]
  have hEqS (y : ES) : φ.symm y=b.symm y := rfl
  have hfg : g z=f p := congrArg f (φ.left_inv (mem_extChartAt_source p))
  have hg : ContDiffOn ℝ ∞ g φ.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
  have hD : Surjective (fderiv ℝ g z) := by
    change Surjective (fderiv ℝ (f ∘ (extChartAt IE p).symm) (extChartAt IE p p))
    rw [actual_written_native_fderiv_center f hf p]
    exact hp
  have hPos : 0 < liouvilleDensity w p z :=
    actual_original_liouvilleDensity_pos w p z (hEqT ▸ hz)
  let d := liouvilleDensity w p z/2
  have hd : 0<d := half_pos hPos
  have hC : ContinuousAt (liouvilleDensity w p) z :=
    (actual_original_liouvilleDensity_continuousOn w p).continuousAt
      (b.open_target.mem_nhds (hEqT ▸ hz))
  obtain ⟨O,hOd,hO,hzO⟩ := mem_nhds_iff.mp (hC (Ioi_mem_nhds (half_lt_self hPos)))
  let V := O∩φ.target
  have hV : IsOpen V := hO.inter (isOpen_extChartAt_target p)
  obtain ⟨A,W,hA,hgz,hW,_,hWV,hImg,r,hr,hrfin,hLower⟩ :=
    actual_submersion_haar_uniform_lower g V hV z ⟨hzO,hz⟩
      (hg.mono inter_subset_right) hD (volume : Measure ES) ν
  let c := ENNReal.ofReal d*r
  refine ⟨A,hA,hfg ▸ hgz,?_,c,ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hd).ne' hr.ne',
    ENNReal.mul_lt_top (by simp) hrfin,?_⟩
  · intro y hy
    obtain ⟨u,_,hu⟩ := hImg hy
    exact ⟨φ.symm u,hu⟩
  · intro N hNm hNA
    let S := W∩g ⁻¹' N
    have hSφ : S⊆φ.target := fun _ h => (hWV h.1).2
    have hSb : S⊆b.target := hEqT ▸ hSφ
    let g₀ : ES→F := W.piecewise g (fun _ => 0)
    have hM : Measurable g₀ :=
      (hg.continuousOn.mono (fun _ h => (hWV h).2)).measurable_piecewise
        continuous_const.continuousOn hW.measurableSet
    have hSm : MeasurableSet S := by
      have he : S=W∩g₀ ⁻¹' N := by
        ext y
        by_cases hy : y∈W
        · simp only [S,mem_inter_iff,hy,true_and,mem_preimage,g₀,piecewise_eq_of_mem _ _ _ hy]
        · simp only [S,mem_inter_iff,hy,false_and]
      rw [he]
      exact hW.measurableSet.inter (hM hNm)
    have hBound : ∀ᵐ y ∂(volume : Measure ES).restrict S,
        ENNReal.ofReal d≤ENNReal.ofReal (liouvilleDensity w p y) :=
      (ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy =>
        ENNReal.ofReal_le_ofReal (hOd (hWV hy.1).1).le)
    have hMass : ENNReal.ofReal d * (volume : Measure ES) S ≤ η.measure (b.symm '' S) := by
      rw [η.local_density p S hSm hSb]
      have h := lintegral_mono_ae hBound
      rwa [lintegral_const,Measure.restrict_apply_univ] at h
    have hSub : b.symm '' S ⊆ f ⁻¹' N := by
      rintro _ ⟨y,hy,rfl⟩
      change f (b.symm y)∈N
      rw [←hEqS y]
      exact hy.2
    calc
      c*ν N = ENNReal.ofReal d * (r*ν N) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal d * (volume : Measure ES) S := mul_le_mul_right (hLower N hNm hNA) _
      _ ≤ η.measure (b.symm '' S) := hMass
      _ ≤ η.measure (f ⁻¹' N) := measure_mono hSub
      _ = duistermaatHeckmanMeasure η f N := (Measure.map_apply hf.continuous.measurable hNm).symm

#print axioms actual_original_liouville_regular_source_uniform_lower
end CannasHarness.Smooth.Ch30RegularPositivity
