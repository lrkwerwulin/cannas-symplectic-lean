import CannasHarness.Chapter30ActualFiniteStabilizerRefinementMeasure
import CannasHarness.Chapter30ActualBetaNativeWindowMeasure
import CannasHarness.Chapter30ActualInvariantBetaQuotientShrink
import CannasHarness.Chapter30ActualIsotropyOpenOrbitPatch

/-! Re-center one genuine invariant beta-window at an arbitrary
point, retaining the literal smaller stabilizer. Use the actual
Borel beta measures in the two different chart domains, not a
chosen common normalization or a free-orbit assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
open Ch30ActualLiteralSliceIsotropy Ch30ActualEffectiveLinearModel Ch30ActualInvariantBeta
open Ch30ActualReducedBeta

section Comparison
variable {K L Q : Type*} [Group K] [MulAction K L]
  [TopologicalSpace L] [TopologicalSpace Q] [MeasurableSpace L] [MeasurableSpace Q]
variable {x : L}

structure ActualBetaRefinementComparison (K : Type*) [Group K] [MulAction K L] (p : L→Q)
    (V : Opens L) (U : ActualFiniteIsotropyNeighborhood K x) (O : Opens Q)
    (hO : p '' (U.carrier:Set L)=(O:Set Q)) (σ τ : Measure L) : Prop where
  coarse_saturated : p ⁻¹' (p '' (V:Set L))=(V:Set L)
  inside_coarse : p ⁻¹' (O:Set Q)⊆(V:Set L)
  exact_sheets : (⋃ r : K ⧸ MulAction.stabilizer K x,
      actualStabilizerCosetSheet (MulAction.stabilizer K x) (U.carrier:Set L) r)=p ⁻¹' (O:Set Q)
  disjoint_sheets : Pairwise (Disjoint on
    actualStabilizerCosetSheet (MulAction.stabilizer K x) (U.carrier:Set L))
  open_sheets : ∀ r,IsOpen (actualStabilizerCosetSheet (MulAction.stabilizer K x) (U.carrier:Set L) r)
  actual_open_quotient : IsOpenQuotientMap (actualShrunkenOrbitMap p U.carrier O hO)
  exact_smaller_orbits :
    let H := MulAction.stabilizer K x
    letI := actualIsotropyNeighborhoodAction U
    ∀ u v,actualShrunkenOrbitMap p U.carrier O hO u=actualShrunkenOrbitMap p U.carrier O hO v ↔
      u∈MulAction.orbit H v
  beta_restriction : σ.restrict U.carrier=τ
  equal_sheet_masses : ∀ B : Set Q,MeasurableSet B →
    ∀ r : K ⧸ MulAction.stabilizer K x,
      let C := actualStabilizerCosetSheet (MulAction.stabilizer K x) (p ⁻¹' B ∩ (U.carrier:Set L)) r
      MeasurableSet C ∧ σ C=τ (p ⁻¹' B)
  total_mass_index : ∀ B : Set Q,MeasurableSet B →
    σ (p ⁻¹' (B ∩ (O:Set Q))) =
      (Nat.card (K ⧸ MulAction.stabilizer K x):ℝ≥0∞)*τ (p ⁻¹' B)
  same_full_normalization : (actualFiniteChartPushforward K p σ).restrict O =
    actualFiniteChartPushforward (MulAction.stabilizer K x) p τ
  same_on_literal_open :
    Measure.comap (Subtype.val : O→Q) (actualFiniteChartPushforward K p σ)=
      actualFiniteChartPushforward (MulAction.stabilizer K x) (actualShrunkenOrbitMap p U.carrier O hO)
        (Measure.comap (Subtype.val : U.carrier→L) τ)

variable [Finite K] [ContinuousConstSMul K L] [BorelSpace L] [BorelSpace Q]

theorem actual_beta_refinement_comparison_of_true_measure
    (p : L→Q) (hp : Continuous p) (ho : IsOpenMap p)
    (hF : ∀ u v,p u=p v ↔ u∈MulAction.orbit K v)
    (V : Opens L) (hV : ∀ (k : K) z,k•z∈V ↔ z∈V)
    (U : ActualFiniteIsotropyNeighborhood K x) (hUV : (U.carrier:Set L)⊆(V:Set L))
    (O : Opens Q) (hO : p '' (U.carrier:Set L)=(O:Set Q))
    (σ τ : Measure L) (hInv : ∀ (k : K) B,MeasurableSet B→σ ((fun z : L=>k•z) '' B)=σ B)
    (hτ : σ.restrict U.carrier=τ) :
    ActualBetaRefinementComparison K p V U O hO σ τ := by
  let H := MulAction.stabilizer K x
  let P := actualShrunkenOrbitMap p U.carrier O hO
  let j : O→Q := Subtype.val
  let i : U.carrier→L := Subtype.val
  letI := actualIsotropyNeighborhoodAction U
  have hQ := actual_shrunken_orbit_map_open_quotient p hp ho U.carrier O hO
  have hV' := actual_invariant_orbit_saturated p hF (V:Set L) hV
  have hSub : p ⁻¹' (O:Set Q)⊆(V:Set L) := by
    rw [←hV',←hO]
    exact preimage_mono (image_mono hUV)
  obtain ⟨hU,hDis,hOpen⟩ := actual_stabilizer_coset_saturation_open U p hF
  rw [hO] at hU
  have hOrbit (u v : U.carrier) :
      P u=P v ↔ u∈MulAction.orbit H v :=
    (Subtype.coe_injective.eq_iff.symm.trans (hF u.val v.val)).trans
      (actual_isotropy_neighborhood_orbits_iff U u v)
  have hMass (B : Set Q) (hB : MeasurableSet B) :
      σ (p ⁻¹' B ∩ (U.carrier:Set L))=τ (p ⁻¹' B) := by
    rw [←hτ,Measure.restrict_apply (hp.measurable hB)]
  have hFull := actual_finite_stabilizer_normalized_pushforward_refinement p hp ho hF σ hInv U
  rw [hO,hτ] at hFull
  refine ⟨hV',hSub,hU,hDis,hOpen,hQ,hOrbit,hτ,?_,?_,hFull,?_⟩
  · intro B hB r
    obtain ⟨hM,hEq⟩ := (actual_stabilizer_coset_borel_preimage_mass p hF σ hInv U B
      (hp.measurable hB)).1 r
    exact ⟨hM,hEq.trans (hMass B hB)⟩
  · intro B hB
    have h := (actual_stabilizer_coset_borel_preimage_mass p hF σ hInv U B (hp.measurable hB)).2
    rwa [hO,hMass B hB] at h
  · have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe O.isOpen.measurableSet
    have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe U.carrier.isOpen.measurableSet
    have hRe : τ.restrict (U.carrier:Set L)=τ := by
      rw [←hτ,Measure.restrict_restrict U.carrier.isOpen.measurableSet,inter_self]
    have hM : Measure.map i (Measure.comap i τ)=τ := by
      rw [hi.map_comap,Subtype.range_coe,hRe]
    have hPush : Measure.map j (actualFiniteChartPushforward H P (Measure.comap i τ))=
        actualFiniteChartPushforward H p τ := by
      rw [actualFiniteChartPushforward,Measure.map_smul,Measure.map_map hj.measurable
        hQ.continuous.measurable]
      have he : j∘P=p∘i := rfl
      rw [he,←Measure.map_map hp.measurable hi.measurable,hM]
      rfl
    have hComap : Measure.comap j ((actualFiniteChartPushforward K p σ).restrict O)=
        Measure.comap j (actualFiniteChartPushforward K p σ) := by
      rw [hj.comap_restrict]
      have he : j ⁻¹' (O:Set Q)=univ := by ext y; simp [j]
      rw [he,Measure.restrict_univ]
    rw [←hComap,hFull,←hPush,hj.comap_map]
end Comparison

section Native
variable {K E L Q : Type*} [Group K] [MulAction K L] [Finite K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [T2Space L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
  [TopologicalSpace Q] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace Q] [BorelSpace Q] {m : ℕ}
local notation "EU" => RealCoordinates (2*m)
local notation "IE" => 𝓘(ℝ,E)

def ActualBetaIsotropyRefinement (K : Type*) [Group K] [MulAction K L]
    (β : SymplecticForm E L) (a b : EU≃L[ℝ]E) (u : L)
    (V : Opens L) (p : L→Q) (x : L) : Prop :=
  ∃ (U : ActualFiniteIsotropyNeighborhood K x) (O : Opens Q)
    (hO : p '' (U.carrier:Set L)=(O:Set Q)),
    (U.carrier:Set L)⊆(V:Set L) ∧
    (U.carrier:Set L)⊆(chartAt E x).source ∧ p x∈O ∧
    ActualBetaRefinementComparison K p V U O hO
      (actualBetaNativeWindowMeasure β a u V) (actualBetaNativeWindowMeasure β b x U.carrier)

theorem actual_beta_isotropy_refinement_from_signed_action
    (β : SymplecticForm E L) (a b : EU≃L[ℝ]E) (u : L)
    (V : Opens L) (hV : (V:Set L)⊆(chartAt E u).source)
    (hiV : ∀ (k : K) z,k•z∈V ↔ z∈V)
    (p : L→Q) (hp : Continuous p) (ho : IsOpenMap p)
    (hF : ∀ w z,p w=p z ↔ w∈MulAction.orbit K z)
    (hs : ∀ k : K,ContMDiff IE IE ∞ (fun z : L=>k•z))
    (hβ : ∀ k : K,Form.pullback (fun z : L=>k•z) β.form=β.form)
    (x : L) (hx : x∈V) :
    ActualBetaIsotropyRefinement K β a b u V p x := by
  letI : ContinuousConstSMul K L := ⟨fun k=>(hs k).continuous⟩
  let B : Opens L := ⟨(V:Set L) ∩ (chartAt E x).source,V.isOpen.inter (chartAt E x).open_source⟩
  obtain ⟨U,hU⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=K) x B
    ⟨hx,mem_chart_source E x⟩
  let O : Opens Q := ⟨p '' (U.carrier:Set L),ho _ U.carrier.isOpen⟩
  let σ := actualBetaNativeWindowMeasure β a u V
  let τ := actualBetaNativeWindowMeasure β b x U.carrier
  have hRestr : σ.restrict U.carrier=τ :=
    (actual_beta_native_window_measure_restrict β a u U.carrier V (fun _ hz=>(hU hz).1)).trans
      (actual_beta_native_window_measure_change_chart β a b u x U.carrier
        (fun _ hz=>hV (hU hz).1) (fun _ hz=>(hU hz).2))
  have hInv (k : K) (C : Set L) (_ : MeasurableSet C) :
      σ ((fun z : L=>k•z) '' C)=σ C := by
    let f : L→L := fun z=>k•z
    have hEq : (V:Set L)=f '' (V:Set L) := by
      ext y
      constructor
      · intro hy
        refine ⟨k⁻¹•y,(hiV k⁻¹ y).mpr hy,?_⟩
        exact smul_inv_smul k y
      · rintro ⟨z,hz,rfl⟩
        exact (hiV k z).mpr hz
    let e : L≃ₜL := Homeomorph.smul k
    have he : MeasurableEmbedding f := e.toMeasurableEquiv.measurableEmbedding
    have hm : Measure.map f σ=σ :=
      actual_beta_native_window_measure_transport β β a a u u f (hs k) he.injective (hβ k) V V hV hV hEq
    change σ (f '' C)=σ C
    calc
      σ (f '' C)=(Measure.map f σ) (f '' C) := congrArg (fun ν : Measure L=>ν (f '' C)) hm.symm
      _=σ C := by rw [he.map_apply,preimage_image_eq _ he.injective]
  refine ⟨U,O,rfl,fun _ hz=>(hU hz).1,fun _ hz=>(hU hz).2,
    ⟨x,U.center_mem,rfl⟩,?_⟩
  exact actual_beta_refinement_comparison_of_true_measure p hp ho hF V hiV U
    (fun _ hz=>(hU hz).1) O rfl σ τ hInv hRestr
end Native

#print axioms ActualBetaRefinementComparison
#print axioms actual_beta_refinement_comparison_of_true_measure
#print axioms ActualBetaIsotropyRefinement
#print axioms actual_beta_isotropy_refinement_from_signed_action

end CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
