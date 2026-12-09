import CannasHarness.CodexAIGCChapter24NativeSliceIdentification
import CannasHarness.CodexAIGCChapter24NativeLocalGaugeInverse
import CannasHarness.CodexAIGCChapter24NativeOrbitQuotientTopology

/-! Cannas da Silva §24.5, frozen p.158:b004: a genuine local topological
orbit-quotient chart at a regular point of a compact commutative
Hamiltonian action. The finite group is the actual stabilizer and the
quotient map is induced by inclusion of the actual nonlinear slice.
No smooth orbifold overlap data or reduced form is asserted. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Topology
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

/-- The true orbit class of a regular moment point has an actual open
neighborhood homeomorphic to its genuine slice quotient. The inclusion
of the slice induces the open embedding, and the model is the genuine
transverse moment kernel equipped with a finite local action. -/
theorem momentRegular_exists_nativeSliceQuotientChart
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    let X := NativeMomentLevel μ (μ p)
    letI := commMomentLevelAction ψ η μ hμ (μ p)
    let B := Quotient (MulAction.orbitRel G X)
    let π := Quotient.mk (MulAction.orbitRel G X)
    ∃ (N : Submodule ℝ (momentKernel (E := E) μ p))
      (P : E →L[ℝ] (orbitLinear ψ p).range),
      IsCompl (orbitInMomentKernel ψ μ p) N ∧
      momentCutKernel μ p P = N.map (momentKernel (E := E) μ p).subtype ∧
      let Z := (F × (orbitLinear ψ p).range) × momentCutKernel μ p P
      ∃ e : OpenPartialHomeomorph M Z,
        p ∈ e.source ∧ e p = ((μ p,0),0) ∧
        ContMDiffOn Iₑ 𝓘(ℝ,Z) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ,Z) Iₑ ∞ e.symm e.target ∧
        let S : Set X := {x | x.val ∈ e.source ∧ (e x.val).1 = (μ p,0)}
        ∃ hS : ∀ h : ψ.stabilizer p, MapsTo ((h : G) • ·) S S,
          letI := sliceRestrictedAction (ψ.stabilizer p) S hS
          let Q := Quotient (MulAction.orbitRel (ψ.stabilizer p) S)
          ∃ j : Q → B,
            IsOpenEmbedding j ∧ IsOpen (range j) ∧ π ⟨p,rfl⟩ ∈ range j ∧
            (∀ x : S, j (Quotient.mk (MulAction.orbitRel (ψ.stabilizer p) S) x) = π x.val) ∧
            ∃ J : Q ≃ₜ range j, ∀ q, (J q).val = j q := by
  dsimp only
  let X := NativeMomentLevel μ (μ p)
  letI := commMomentLevelAction ψ η μ hμ (μ p)
  letI : ContinuousSMul G X := ⟨by
    change Continuous (fun z : G × X ↦
      (⟨ψ.action z.1 z.2.val,_⟩ : X))
    exact (ψ.smooth.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  letI : Finite ↥(ψ.stabilizer p) := stabilizer_finite_of_moment_regular ψ η μ hμ p hreg
  letI : Fintype ↥(ψ.stabilizer p) := Fintype.ofFinite _
  obtain ⟨N,_,hC,hN,_⟩ := momentRegular_exists_stabilizerInvariant_tangentSlice ψ η μ hμ p hreg
  obtain ⟨P,hP,hPA,hK⟩ := exists_nativeAmbientSliceProjection ψ η μ hμ p N hC hN
  obtain ⟨C,_⟩ := exists_nativeFiniteEquivariantChart ψ p
  obtain ⟨e,he,he0,_,hEq,hSm,hInv,_,_,hStab,hOnly⟩ :=
    exists_nativeIdentifyingGaugeSlice_of_projection ψ η μ hμ p hreg C P hP hPA
  have hO := (moment_surjective_iff_orbit_injective ψ η μ hμ p).mp hreg
  obtain ⟨U,hU,hpU,γ,hγ,hγ0,hγ1⟩ := exists_nativeLocalGaugeCorrection ψ p C P hP hO
  letI : MulAction G M :=
    { smul := ψ.action
      one_smul := ψ.one
      mul_smul := ψ.mul }
  letI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  have hStabEq : MulAction.stabilizer G p = ψ.stabilizer p := rfl
  letI : Finite ↥(MulAction.stabilizer G p) :=
    hStabEq.symm ▸ (inferInstance : Finite ↥(ψ.stabilizer p))
  obtain ⟨T,hT,hpT,hTsub,hTInv⟩ := exists_open_invariant_core (G := G) p U hU hpU
  let c := e.restrOpen T hT
  have hpC : p ∈ c.source := ⟨he,hpT⟩
  have hc0 : c p = ((μ p,0),0) := he0
  let S : Set X := {x | x.val ∈ c.source ∧ (c x.val).1 = (μ p,0)}
  have hSInv (h : ψ.stabilizer p) : MapsTo ((h : G) • ·) S S := by
    intro x hx
    have hs := hStab h (show x.val ∈ e.source ∧ (e x.val).1 = (μ p,0) from ⟨hx.1.1,hx.2⟩)
    exact ⟨⟨hs.1,hTInv h hx.1.2⟩,hs.2⟩
  have hSOnly (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (g : G) (hg : g • x = y) :
      g ∈ ψ.stabilizer p :=
    hOnly g x.val y.val ⟨hx.1.1,hx.2⟩ ⟨hy.1.1,hy.2⟩ (congrArg Subtype.val hg)
  let a : M → M := fun x ↦ ψ.action (γ x) x
  have ha : ContinuousOn a U := ψ.smooth.continuous.comp_continuousOn (hγ.prodMk continuousOn_id)
  let V₀ := U ∩ a ⁻¹' c.source
  have hV₀ : IsOpen V₀ := ha.isOpen_inter_preimage hU c.open_source
  let V : Set X := Subtype.val ⁻¹' V₀
  have hV : IsOpen V := hV₀.preimage continuous_subtype_val
  have hSγ (x : X) (hx : x ∈ S) : γ x.val = 1 := by
    have hg := congrArg Prod.snd ((hEq x.val hx.1.1).symm.trans hx.2)
    exact hγ1 x.val (hTsub hx.1.2) hg
  have hSV : S ⊆ V := by
    intro x hx
    refine ⟨hTsub hx.1.2,?_⟩
    change ψ.action (γ x.val) x.val ∈ c.source
    rw [hSγ x hx,ψ.one]
    exact hx.1
  let a' : V → X := fun x ↦ γ x.val.val • x.val
  have ha'S (x : V) : a' x ∈ S := by
    have hx : x.val.val ∈ V₀ := x.property
    have hS₁ : (a' x).val ∈ c.source := hx.2
    refine ⟨hS₁,?_⟩
    have hP₀ : P (C.map (a' x).val) = 0 := hγ0 x.val.val hx.1
    exact (hEq (a' x).val hS₁.1).trans (Prod.ext (a' x).property hP₀)
  let r : V → S := fun x ↦ ⟨a' x,ha'S x⟩
  have hCγ : Continuous (fun x : V ↦ γ x.val.val) := hγ.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) (fun x ↦ x.property.1)
  have hCa : Continuous a' := hCγ.smul continuous_subtype_val
  have hCr : Continuous r := hCa.subtype_mk _
  have hFix (x : S) : (r ⟨x.val,hSV x.property⟩).val = x.val := by
    change γ x.val.val • x.val = x.val
    rw [hSγ x.val x.property,one_smul]
  have hOrb (x : V) : ∃ g : G, g • x.val = (r x).val := ⟨γ x.val.val,rfl⟩
  obtain ⟨j,hj,hjEq⟩ :=
    exists_sliceQuotient_openEmbedding (ψ.stabilizer p) S hSInv hSOnly V hV hSV r hCr hFix hOrb
  refine ⟨N,P,hC,momentCutKernel_eq_image_of_transverse μ p P N hK,c,hpC,hc0,
    hSm.mono inter_subset_left,hInv.mono inter_subset_left,hSInv,j,hj,hj.isOpen_range,?_,hjEq,?_⟩
  · let q : S := ⟨⟨p,rfl⟩,hpC,congrArg Prod.fst hc0⟩
    exact ⟨_,hjEq q⟩
  · exact ⟨hj.toIsEmbedding.toHomeomorph,fun _ ↦ rfl⟩

end CannasHarness.Smooth.Ch24FiniteSlice
