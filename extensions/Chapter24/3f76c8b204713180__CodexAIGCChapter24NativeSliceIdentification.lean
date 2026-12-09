import CannasHarness.CodexAIGCChapter24NativeGauge
import CannasHarness.CodexAIGCChapter24NativeInvariantLocalSlice
import CannasHarness.CodexAIGCChapter24NativeTransporter

/-! Cannas da Silva §24.5, frozen p.158:b004: on one explicit shrink
of the actual regular-level gauge slice, orbit identifications are
exactly those by the point's true finite stabilizer. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "Iₑ" => 𝓘(ℝ,E)
local notation "F" => (D →L[ℝ] ℝ)

/-- On an invariant open neighborhood of the regular point, the
actual moment/gauge face of the previously established implicit chart
has no identifications by group elements outside the stabilizer. The
ambient manifold and moment fiber are the original point sets. -/
theorem exists_nativeIdentifyingGaugeSlice_of_projection
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p))
    [Finite ↥(ψ.stabilizer p)] (C : NativeFiniteEquivariantChart ψ p)
    (P : E →L[ℝ] (orbitLinear ψ p).range)
    (hP : ∀ o : (orbitLinear ψ p).range, P o.val = o)
    (hPA : ∀ (g : ψ.stabilizer p) v, P (stabilizerTangent ψ p g v) = P v) :
    let O := (orbitLinear ψ p).range
    let Z := (F × O) × momentCutKernel μ p P
    ∃ e : OpenPartialHomeomorph M Z,
      p ∈ e.source ∧ e p = ((μ p,0),0) ∧ e.source ⊆ C.map.source ∧
      (∀ x ∈ e.source, (e x).1 = (μ x,P (C.map x))) ∧
      ContMDiffOn Iₑ 𝓘(ℝ,Z) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,Z) Iₑ ∞ e.symm e.target ∧
      let S := {x ∈ e.source | (e x).1 = (μ p,0)}
      p ∈ S ∧ (∀ x ∈ S, μ x = μ p) ∧
      (∀ h : ψ.stabilizer p, MapsTo (ψ.action h.val) S S) ∧
      ∀ g x y, x ∈ S → y ∈ S → ψ.action g x = y → g ∈ ψ.stabilizer p := by
  dsimp only
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ,D)) (n := ∞)
  letI : MulAction G M :=
    { smul := ψ.action
      one_smul := ψ.one
      mul_smul := ψ.mul }
  letI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  have hStab : MulAction.stabilizer G p = ψ.stabilizer p := rfl
  letI : Finite ↥(MulAction.stabilizer G p) := hStab.symm ▸ (inferInstance : Finite ↥(ψ.stabilizer p))
  have ho := (moment_surjective_iff_orbit_injective ψ η μ hμ p).mp hreg
  obtain ⟨N,U,hNo,hN,hUo,hU,hLocal⟩ := exists_nativeGauge_no_small_motion ψ p C P hP ho
  obtain ⟨V,hVo,hV,hVU,hVInv⟩ := exists_open_invariant_core (G := G) p U hUo hU
  let S₀ : Set M := {x ∈ C.map.source ∩ V | μ x = μ p ∧ P (C.map x) = 0}
  have hSInv (h : MulAction.stabilizer G p) : MapsTo ((h : G) • ·) S₀ S₀ := by
    intro x hx
    refine ⟨⟨C.sourceInvariant h hx.1.1,hVInv h hx.1.2⟩,?_,?_⟩
    · exact (momentValue_preserved_comm ψ η μ hμ h.val x).trans hx.2.1
    · change P (C.map (ψ.action h.val x)) = 0
      rw [C.equivariant h x hx.1.1,hPA]
      exact hx.2.2
  have hSmall : ∀ g ∈ N, ∀ x ∈ S₀, ∀ y ∈ S₀, g • x = y → g = 1 := by
    intro g hg x hx y hy hxy
    exact hLocal g hg x (hVU hx.1.2) y hx.2.2 hy.2.2 hxy
  obtain ⟨W,hWo,hW,_,hOnly⟩ :=
    exists_invariant_transporter_shrink p S₀ hSInv N hNo hN hSmall
  obtain ⟨e,he,heC,he0,heEq,heSm,heInv⟩ := exists_nativeMomentCutChart ψ η μ hμ p hreg C P hP
  obtain ⟨T,hTo,hT,hTsub,hTInv⟩ := exists_open_invariant_core (G := G)
    p (e.source ∩ (V ∩ W)) (e.open_source.inter (hVo.inter hWo)) ⟨he,hV,hW⟩
  let c := e.restrOpen T hTo
  have hpC : p ∈ c.source := ⟨he,hT⟩
  have hp0 : c p = ((μ p,0),0) := he0
  have hCEq : ∀ x ∈ c.source, (c x).1 = (μ x,P (C.map x)) := fun x hx ↦ heEq x hx.1
  have hCsub : c.source ⊆ C.map.source := fun x hx ↦ heC hx.1
  have hCInv (h : ψ.stabilizer p) : MapsTo (ψ.action h.val) c.source c.source := by
    intro x hx
    have ht := hTInv h hx.2
    change ψ.action h.val x ∈ T at ht
    exact ⟨(hTsub ht).1,ht⟩
  refine ⟨c,hpC,hp0,hCsub,hCEq,heSm.mono inter_subset_left,heInv.mono inter_subset_left,
    ⟨hpC,congrArg Prod.fst hp0⟩,?_,?_,?_⟩
  · intro x hx
    exact congrArg Prod.fst ((hCEq x hx.1).symm.trans hx.2)
  · intro h x hx
    refine ⟨hCInv h hx.1,?_⟩
    rw [hCEq _ (hCInv h hx.1),momentValue_preserved_comm ψ η μ hμ,
      C.equivariant h x (hCsub hx.1),hPA]
    exact (hCEq x hx.1).symm.trans hx.2
  · intro g x y hx hy hxy
    have hSub (z : M) (hz : z ∈ c.source ∧ (c z).1 = (μ p,0)) : z ∈ S₀ ∩ W := by
      have hh := (hCEq z hz.1).symm.trans hz.2
      have ht := hTsub hz.1.2
      exact ⟨⟨⟨hCsub hz.1,ht.2.1⟩,congrArg Prod.fst hh,congrArg Prod.snd hh⟩,ht.2.2⟩
    exact hOnly g x y (hSub x hx) (hSub y hy) hxy

/-- No assumed local slice or quotient: the actual nonlinear cut at
a regular moment point has an invariant shrink whose entire original
group orbit equivalence is exactly the finite stabilizer equivalence. -/
theorem momentRegular_exists_identifying_nonLinearSlice
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    ∃ (N : Submodule ℝ (momentKernel (E := E) μ p))
      (P : E →L[ℝ] (orbitLinear ψ p).range),
      IsCompl (orbitInMomentKernel ψ μ p) N ∧
      momentCutKernel μ p P = N.map (momentKernel (E := E) μ p).subtype ∧
      let Z := (F × (orbitLinear ψ p).range) × momentCutKernel μ p P
      ∃ e : OpenPartialHomeomorph M Z,
        p ∈ e.source ∧ e p = ((μ p,0),0) ∧
        ContMDiffOn Iₑ 𝓘(ℝ,Z) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ,Z) Iₑ ∞ e.symm e.target ∧
        let S := {x ∈ e.source | (e x).1 = (μ p,0)}
        p ∈ S ∧ (∀ x ∈ S, μ x = μ p) ∧
        (∀ h : ψ.stabilizer p, MapsTo (ψ.action h.val) S S) ∧
        ∀ x ∈ S, ∀ y ∈ S, (∃ g : G, ψ.action g x = y) ↔
          ∃ h : ψ.stabilizer p, ψ.action h.val x = y := by
  letI : Finite ↥(ψ.stabilizer p) := stabilizer_finite_of_moment_regular ψ η μ hμ p hreg
  letI : Fintype ↥(ψ.stabilizer p) := Fintype.ofFinite _
  obtain ⟨N,_,hC,hN,_⟩ := momentRegular_exists_stabilizerInvariant_tangentSlice ψ η μ hμ p hreg
  obtain ⟨P,hP,hPA,hK⟩ := exists_nativeAmbientSliceProjection ψ η μ hμ p N hC hN
  obtain ⟨C,_⟩ := exists_nativeFiniteEquivariantChart ψ p
  obtain ⟨e,he,he0,_,_,hSm,hInv,hpS,hLev,hStab,hOnly⟩ :=
    exists_nativeIdentifyingGaugeSlice_of_projection ψ η μ hμ p hreg C P hP hPA
  refine ⟨N,P,hC,momentCutKernel_eq_image_of_transverse μ p P N hK,
    e,he,he0,hSm,hInv,hpS,hLev,hStab,?_⟩
  intro x hx y hy
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨⟨g,hOnly g x y hx hy hg⟩,hg⟩
  · rintro ⟨h,hh⟩
    exact ⟨h.val,hh⟩

end CannasHarness.Smooth.Ch24FiniteSlice
