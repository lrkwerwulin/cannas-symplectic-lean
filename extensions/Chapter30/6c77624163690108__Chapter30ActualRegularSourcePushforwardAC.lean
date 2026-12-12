import CannasHarness.Chapter30ActualNativeChartHaarRegular
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! The actual regular SOURCE restriction, and its exact accounting
inside the original pushforward. No critical-source null, full
rank, or finite kernel is assumed for the regular contribution. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30DirectRegularSource

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- Push only the original measure restricted to its actual open
full-rank SOURCE. Critical points may have arbitrarily large mass;
regular points over values which also have critical preimages remain
included. -/
theorem actual_native_regular_source_pushforward_ac
    (f : M → F) (hf : ContMDiff IE IF ∞ f)
    (η : Measure M) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (hη : NativeChartHaarAC η κ)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    Measure.map f (η.restrict (actualNativeRegularSource (E:=E) f)) ≪ ν := by
  classical
  intro N hN
  let A := toMeasurable ν N
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA0 : ν A=0 := (measure_toMeasurable N).trans hN
  apply measure_mono_null (subset_toMeasurable _ N)
  rw [Measure.map_apply hf.continuous.measurable hAm,
    Measure.restrict_apply (hf.continuous.measurable hAm)]
  let R := actualNativeRegularSource (E:=E) f
  change η ((f ⁻¹' A)∩R)=0
  by_cases hR : R.Nonempty
  · letI : Nonempty R := nonempty_subtype.mpr hR
    have hLoc (p : R) := actual_native_regular_source_null_preimages_locally f hf p.1 p.2 η κ hη ν
    choose U hU hIn hZero using hLoc
    have hAll : R⊆⋃ p : R,U p := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hIn ⟨p,hp⟩⟩
    obtain ⟨g,hg⟩ :=
      (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover U hU hAll
    apply measure_mono_null _ (measure_iUnion_null (fun i => hZero (g i) A hAm hA0))
    intro p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hg hp.2)
    exact mem_iUnion.mpr ⟨j,hj,hp.1⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hR,inter_empty,measure_empty]

/-- Literal original local-density input in the existing native atlas.
No global source-null hypothesis or symbol standing in for the original
pushforward. -/
theorem actual_native_regular_source_pushforward_ac_of_local_density
    (f : M → F) (hf : ContMDiff IE IF ∞ f)
    (η : Measure M) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (ρ : M → E → ℝ≥0∞)
    (hρ : ∀ p : M, ∀ S : Set E, MeasurableSet S → S⊆(chartAt E p).target →
      η ((chartAt E p).symm '' S) = ∫⁻ y in S, ρ p y ∂κ)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    Measure.map f (η.restrict (actualNativeRegularSource (E:=E) f)) ≪ ν :=
  actual_native_regular_source_pushforward_ac f hf η κ
    (actual_native_chart_haar_ac_of_local_density η κ ρ hρ) ν

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] in
theorem actual_native_regular_critical_pushforward_add
    (f : M → F) (hf : ContMDiff IE IF ∞ f) (η : Measure M) :
    let R := actualNativeRegularSource (E:=E) f
    Measure.map f η=Measure.map f (η.restrict R)+Measure.map f (η.restrict Rᶜ) := by
  let R := actualNativeRegularSource (E:=E) f
  have hm : MeasurableSet R := (actual_native_regular_source_open f hf).measurableSet
  calc
    Measure.map f η = Measure.map f (η.restrict R+η.restrict Rᶜ) :=
      congrArg (Measure.map f) (η.restrict_add_restrict_compl hm).symm
    _ = _ := Measure.map_add _ _ hf.continuous.measurable

/-- The ACTUAL unrestricted pushforward on any literal measurable
regular-value window is exactly the regular-source piece restricted
to that window, hence absolutely continuous there. -/
theorem actual_native_regular_value_restriction_eq_and_ac
    (f : M → F) (hf : ContMDiff IE IF ∞ f)
    (η : Measure M) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (hη : NativeChartHaarAC η κ) (ν : Measure F) [Measure.IsAddHaarMeasure ν]
    (V : Set F) (hV : MeasurableSet V)
    (hReg : f ⁻¹' V ⊆ actualNativeRegularSource (E:=E) f) :
    (Measure.map f η).restrict V=
      (Measure.map f (η.restrict (actualNativeRegularSource (E:=E) f))).restrict V ∧
    (Measure.map f η).restrict V ≪ ν := by
  let R := actualNativeRegularSource (E:=E) f
  have hmf : Measurable f := hf.continuous.measurable
  have h : (Measure.map f η).restrict V = (Measure.map f (η.restrict R)).restrict V := by
    ext T hm
    rw [Measure.restrict_apply hm,Measure.restrict_apply hm,Measure.map_apply hmf (hm.inter hV),
      Measure.map_apply hmf (hm.inter hV),Measure.restrict_apply (hmf (hm.inter hV))]
    congr 1
    exact (Set.inter_eq_self_of_subset_left (fun p hp => hReg hp.2)).symm
  refine ⟨h,?_⟩
  rw [h]
  exact Measure.absolutelyContinuous_restrict.trans
    (actual_native_regular_source_pushforward_ac f hf η κ hη ν)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [SecondCountableTopology M] in
/-- The critical contribution lives on the closure of the literal
critical image, whether or not the latter is measurable or null. -/
theorem actual_native_critical_pushforward_closed_carrier
    (f : M → F) (hf : Measurable f) (η : Measure M) :
    let C := (actualNativeRegularSource (E:=E) f)ᶜ
    (Measure.map f (η.restrict C)) (closure (f '' C))ᶜ=0 := by
  let C := (actualNativeRegularSource (E:=E) f)ᶜ
  let A := closure (f '' C)
  have hm : MeasurableSet Aᶜ := isClosed_closure.measurableSet.compl
  change (Measure.map f (η.restrict C)) Aᶜ=0
  rw [Measure.map_apply hf hm,Measure.restrict_apply (hf hm)]
  have h : (f ⁻¹' Aᶜ)∩C=∅ :=
    Set.eq_empty_iff_forall_notMem.mpr
      (fun p hp => hp.1 (subset_closure (mem_image_of_mem _ hp.2)))
  rw [h,measure_empty]

/-- This is deliberately conditional on the actual critical IMAGE
being null. Then the two pieces are truly AC/singular, and whole AC is
equivalent to the original critical SOURCE being null. No Sard theorem
or finite-kernel inference is hidden in this statement. -/
theorem actual_native_whole_pushforward_ac_iff_critical_source_null_when_image_null
    (f : M → F) (hf : ContMDiff IE IF ∞ f)
    (η : Measure M) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (hη : NativeChartHaarAC η κ) (ν : Measure F) [Measure.IsAddHaarMeasure ν]
    (hImage : ν (f '' (actualNativeRegularSource (E:=E) f)ᶜ)=0) :
    let R := actualNativeRegularSource (E:=E) f
    (Measure.map f (η.restrict Rᶜ) ⟂ₘ ν) ∧
      (Measure.map f η ≪ ν ↔ η Rᶜ=0) := by
  let R := actualNativeRegularSource (E:=E) f
  let A := toMeasurable ν (f '' Rᶜ)
  have hmf : Measurable f := hf.continuous.measurable
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA0 : ν A=0 := (measure_toMeasurable _).trans hImage
  have hSub : Rᶜ ⊆ f ⁻¹' A := fun p hp =>
    subset_toMeasurable _ _ (mem_image_of_mem f hp)
  refine ⟨⟨Aᶜ,hAm.compl,?_,?_⟩,?_⟩
  · rw [Measure.map_apply hmf hAm.compl,Measure.restrict_apply (hmf hAm.compl)]
    have hz : (f ⁻¹' Aᶜ)∩Rᶜ=∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun p hp => hp.1 (hSub hp.2))
    rw [hz,measure_empty]
  · rw [compl_compl]
    exact hA0
  · constructor
    · intro h
      have hh := h hA0
      rw [Measure.map_apply hmf hAm] at hh
      exact measure_mono_null hSub hh
    · intro h
      have he := actual_native_regular_critical_pushforward_add f hf η
      change Measure.map f η = _ + Measure.map f (η.restrict Rᶜ) at he
      rw [Measure.restrict_eq_zero.mpr h,Measure.map_zero,add_zero] at he
      rw [he]
      exact actual_native_regular_source_pushforward_ac f hf η κ hη ν

#print axioms actual_native_regular_source_pushforward_ac
#print axioms actual_native_regular_source_pushforward_ac_of_local_density
#print axioms actual_native_regular_critical_pushforward_add
#print axioms actual_native_regular_value_restriction_eq_and_ac
#print axioms actual_native_critical_pushforward_closed_carrier
#print axioms actual_native_whole_pushforward_ac_iff_critical_source_null_when_image_null
end CannasHarness.Smooth.Ch30DirectRegularSource
