import CannasHarness.Chapter30ActualFiniteDensityCover
import CannasHarness.Chapter30ActualBookNativeBorelCellCoordinates
import CannasHarness.Chapter30ActualBookFootprintReducedVolume

/-! The true original Liouville moment pushforward on the
whole compact free regular model band. An actual finite
Borel refinement of the original quotient atlas glues the
local physical footprints, including their null seams. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 45000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal BigOperators CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {O : Opens M}
local notation "J" => nativeMomentInterval c

/-- Over the entire actual compact free model band, the true
original moment pushforward has the measurable true reduced
Liouville masses as its density (times the exact absolute
marking scale). Chart ownership is constructed, not assumed.
This does not claim any polynomial or orbifold statement. -/
theorem actual_book_compact_free_band_moment_eq_reduced_volume
    (hc : 0<c)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G)
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hμModel : ∀ q : Z×J, μ (ψ q:M)=(q.2:ℝ))
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n+1) w)
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβs : β.IsSmooth)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hModel : (Form.pullback (fun p : Z×J => (ψ p:M)) w.form : Form (F×ℝ) (Z×J) 2)=
      actualNativeCouplingForm (Form.pullback π omega) α)
    (wred : J→SymplecticForm E B) (hred : ∀ t, (wred t).form=omega-(t:ℝ) • β)
    (ηred : ∀ t : J, LiouvilleMeasure (n:=n) (wred t)) :
    let ρ : ℝ→ℝ≥0∞ := fun t =>
      ENNReal.ofReal |j.scale| * actualBookFootprintReducedMass (n:=n) wred ηred univ t
    Measurable ρ ∧ Measure.map μ (η.measure.restrict (O:Set M))=
      ((volume : Measure ℝ).restrict (Ioo (-c) c)).withDensity ρ := by
  classical
  let I : Set ℝ := Ioo (-c) c
  let ρ : ℝ→ℝ≥0∞ := fun t =>
    ENNReal.ofReal |j.scale| * actualBookFootprintReducedMass (n:=n) wred ηred univ t
  have hAny (b : B) := actual_book_physical_footprint_pushforward_eq_reduced_mass hc b φ π hπ j ψ
    μ hμ hμModel w η omega β hω hβs α hα hβ hNorm hModel wred hred ηred
  choose U hU hLoc using hAny
  let L : B→Opens B := fun b => ⟨(U b:Set B)∩(chartAt E b).source,
    (U b).2.inter (chartAt E b).open_source⟩
  have hL (b : B) : b∈L b := ⟨hU b,mem_chart_source E b⟩
  obtain ⟨k,b,P,hPS,hPM,hPD,hPC⟩ := actual_compact_cover_finite_borel_cells L hL
  let A : Fin k→Set E := fun i => (chartAt E (b i)) '' P i
  have hAC (i : Fin k) :=
    actual_book_native_borel_cell_coordinates (n:=n) (U (b i)) (b i) (P i) (hPM i) (hPS i)
  have hAM (i : Fin k) : MeasurableSet (A i) := (hAC i).1
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  let f : Z×J→M := fun q => (ψ q:M)
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe O.2.measurableSet).comp ψ.toHomeomorph.measurableEmbedding
  have hπm : Measurable π := hπ.projection_smooth.continuous.measurable
  let Q : Fin k→Set (Z×J) := fun i => (π∘Prod.fst) ⁻¹' P i
  let S : Fin k→Set M := fun i => f '' Q i
  have hSM (i : Fin k) : MeasurableSet (S i) :=
    hf.measurableSet_image.mpr ((hπm.comp measurable_fst) (hPM i))
  have hSD : Pairwise (Disjoint on S) := by
    intro i k' hik
    apply Set.disjoint_left.mpr
    rintro m ⟨q,hq,heq⟩ ⟨r,hr,her⟩
    have hqr : q=r := hf.injective (heq.trans her.symm)
    subst r
    exact Set.disjoint_left.mp (hPD hik) hq hr
  have hSC : ⋃ i, S i=(O:Set M) := by
    ext m
    constructor
    · intro hm
      obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hm
      exact (ψ q).2
    · intro hm
      let q := ψ.symm ⟨m,hm⟩
      have hq : f q=m := congrArg Subtype.val (ψ.apply_symm_apply ⟨m,hm⟩)
      have hp : π q.1∈⋃ i, P i := by rw [hPC]; trivial
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨i,q,hi,hq⟩
  let a : Fin k→ℝ→ℝ≥0∞ := fun i t =>
    ∫⁻ x in A i, bookReducedAffineClockWeight (n:=n) omega β (b i) j.scale (x,t) ∂volume
  let g : Fin k→ℝ→ℝ≥0∞ := fun i => I.indicator (a i)
  have hIM : MeasurableSet I := measurableSet_Ioo
  have hgm (i : Fin k) : Measurable (g i) := by
    have hw := book_reduced_affine_clock_weight_measurable (n:=n) omega β hω hβs (b i) j.scale
    let W : ℝ×E→ℝ≥0∞ := fun q => bookReducedAffineClockWeight (n:=n) omega β (b i) j.scale (q.2,q.1)
    have hW : Measurable W := hw.comp measurable_swap
    have ha : Measurable (a i) := hW.lintegral_prod_right' (ν:=(volume:Measure E).restrict (A i))
    exact ha.indicator hIM
  have hAt (i : Fin k) (t : ℝ) (ht : t∈I) :
      g i t=ENNReal.ofReal |j.scale| * (ηred (⟨t,ht⟩:J)).measure (P i) := by
    let u : J := ⟨t,ht⟩
    have hAtarget : A i⊆(chartAt E (b i)).target := fun x hx => ((hAC i).2.1 hx).1
    have hInt := actual_book_reduced_weight_integral_eq_footprint_mass (n:=n) omega β (b i) (A i)
      (hAM i) hAtarget j.scale t (wred u) (ηred u) (hred u)
    rw [(hAC i).2.2] at hInt
    change I.indicator (a i) t=_
    rw [indicator_of_mem ht]
    exact hInt
  have hSpecific (i : Fin k) (T : Set ℝ) (hTm : MeasurableSet T) :
      Measure.map μ (η.measure.restrict (S i)) T=∫⁻ t in T∩I, g i t ∂volume := by
    have hm := hLoc (b i) (A i) (hAC i).2.1 (hAM i) T hTm
    rw [(hAC i).2.2] at hm
    change Measure.map μ (η.measure.restrict (S i)) T=
      ∫⁻ t in T∩I, ENNReal.ofReal |j.scale| *
        actualBookFootprintReducedMass (n:=n) wred ηred (P i) t ∂volume at hm
    rw [hm]
    apply setLIntegral_congr_fun (hTm.inter hIM)
    intro t ht
    change ENNReal.ofReal |j.scale| * actualBookFootprintReducedMass (n:=n) wred ηred (P i) t=g i t
    rw [hAt i t ht.2]
    simp only [actualBookFootprintReducedMass,dif_pos (show t∈Ioo (-c) c from ht.2)]
  have hGlobal := actual_pushforward_finite_cover_density η.measure μ hμ.continuous.measurable
    (volume : Measure ℝ) S (O:Set M) hSC hSM hSD I g hgm hSpecific
  have hsMeas : Measurable (fun t => ∑ i, g i t) := by
    have h (T : Finset (Fin k)) : Measurable (fun t => ∑ i ∈ T, g i t) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hgm i).add ih
    exact h Finset.univ
  have hSumEq : (fun t => ∑ i, g i t)=ρ := by
    funext t
    by_cases ht : t∈I
    · let u : J := ⟨t,ht⟩
      have hMass := measure_iUnion (μ:=(ηred u).measure) hPD hPM
      rw [hPC,tsum_fintype] at hMass
      calc
        _ = ∑ i, ENNReal.ofReal |j.scale| * (ηred u).measure (P i) :=
          Finset.sum_congr rfl (fun i _ => hAt i t ht)
        _ = ENNReal.ofReal |j.scale| * (∑ i, (ηred u).measure (P i)) := (Finset.mul_sum ..).symm
        _ = _ := by
          rw [←hMass]
          change _=ENNReal.ofReal |j.scale| *
            actualBookFootprintReducedMass (n:=n) wred ηred univ t
          rw [actualBookFootprintReducedMass,dif_pos (show t∈Ioo (-c) c from ht)]
    · change (∑ i, I.indicator (a i) t)=ENNReal.ofReal |j.scale| *
          actualBookFootprintReducedMass (n:=n) wred ηred univ t
      simp only [indicator_of_notMem ht,Finset.sum_const_zero,actualBookFootprintReducedMass,
        dif_neg (show t∉Ioo (-c) c from ht),mul_zero]
  rw [hSumEq] at hsMeas hGlobal
  exact ⟨hsMeas,hGlobal⟩

#print axioms actual_book_compact_free_band_moment_eq_reduced_volume
end CannasHarness.Smooth.Ch30BookCircle
