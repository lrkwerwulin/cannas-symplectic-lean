import CannasHarness.CodexAIGCChapter24NativeAveragedDisk
import CannasHarness.CodexAIGCChapter24NativeDiskFace
import CannasHarness.CodexAIGCChapter24NativeEquivariantQuotient
import CannasHarness.CodexAIGCChapter24NativeSliceIdentification
import CannasHarness.CodexAIGCChapter24NativeLocalGaugeInverse

/-! Cannas da Silva §24.5, frozen p.158:b004. A genuine invariant
linear disk models an open neighborhood of the orbit of the regular
moment point. This is not an assertion of smooth orbifold overlaps. -/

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

set_option maxHeartbeats 1000000 in
/-- The actual moment-level orbit quotient has a chart modeled on the
actual linear transverse representation restricted to an invariant
positive-definite disk. The smooth equivariant parametrization
identifies that disk with the actual nonlinear slice. The two quotient
homeomorphisms land in the same open neighborhood and commute exactly
with the projections from the disk and the nonlinear slice. -/
theorem momentRegular_exists_linearDiskQuotientChart
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    let X := NativeMomentLevel μ (μ p)
    let H := ψ.stabilizer p
    letI := commMomentLevelAction ψ η μ hμ (μ p)
    let Q := Quotient (MulAction.orbitRel G X)
    let π := Quotient.mk (MulAction.orbitRel G X)
    ∃ (N : Submodule ℝ (momentKernel (E := E) μ p)) (P : E →L[ℝ] (orbitLinear ψ p).range),
      IsCompl (orbitInMomentKernel ψ μ p) N ∧
      momentCutKernel μ p P = N.map (momentKernel (E := E) μ p).subtype ∧
      ∃ hPA : ∀ (g : H) v, P (stabilizerTangent ψ p g v) = P v,
        let K := momentCutKernel μ p P
        let F₀ := F × (orbitLinear ψ p).range
        let Z := F₀ × K
        let A := momentCutTangent ψ η μ hμ p P hPA
        letI : Finite ↥H := stabilizer_finite_of_moment_regular ψ η μ hμ p hreg
        letI : Fintype ↥H := Fintype.ofFinite _
        ∃ (δ : ℝ) (c : OpenPartialHomeomorph M Z), 0 < δ ∧
          p ∈ c.source ∧ c p = ((μ p,0),0) ∧
          let v₀ : F₀ := (μ p,0)
          let B : Set K := {v | finiteAveragedInner A toEuclidean v v < δ}
          IsOpen B ∧ (0 : K) ∈ B ∧
          ContMDiffOn 𝓘(ℝ,K) Iₑ ∞ (fun v : K ↦ c.symm (v₀,v)) B ∧
          ContMDiffOn Iₑ 𝓘(ℝ,K) ∞ (fun x : M ↦ (c x).2) c.source ∧
          ∃ hB : ∀ g, MapsTo (A g) B B,
            letI := nativeModelDiskAction A (momentCutTangent_one ψ η μ hμ p P hPA)
              (momentCutTangent_mul ψ η μ hμ p P hPA) B hB
            let S : Set X := {x | x.val ∈ c.source ∧ (c x.val).1 = v₀ ∧ (c x.val).2 ∈ B}
            ∃ hS : ∀ h : H, MapsTo ((h : G) • ·) S S,
              letI := sliceRestrictedAction H S hS
              let Qs := Quotient (MulAction.orbitRel H S)
              let Qb := Quotient (MulAction.orbitRel H B)
              ∃ e : B ≃ₜ S,
                (∀ v : B, (e v).val.val = c.symm (v₀,v.val)) ∧
                (∀ x : S, (e.symm x).val = (c x.val.val).2) ∧
                (∀ h : H, ∀ v : B, e (h • v) = h • e v) ∧
                ∃ (U : Set Q), IsOpen U ∧ π ⟨p,rfl⟩ ∈ U ∧
                  ∃ (es : Qs ≃ₜ U) (eb : Qb ≃ₜ U),
                    (∀ x : S, (es (Quotient.mk (MulAction.orbitRel H S) x)).val = π x.val) ∧
                    ∀ v : B, eb (Quotient.mk (MulAction.orbitRel H B) v) =
                      es (Quotient.mk (MulAction.orbitRel H S) (e v)) := by
  dsimp only
  let X := NativeMomentLevel μ (μ p)
  let H := ψ.stabilizer p
  letI := commMomentLevelAction ψ η μ hμ (μ p)
  letI : ContinuousSMul G X := ⟨by
    change Continuous (fun z : G × X ↦ (⟨ψ.action z.1 z.2.val,_⟩ : X))
    exact (ψ.smooth.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  letI : Finite ↥H := stabilizer_finite_of_moment_regular ψ η μ hμ p hreg
  letI : Fintype ↥H := Fintype.ofFinite _
  obtain ⟨N,_,hC,hN,_⟩ := momentRegular_exists_stabilizerInvariant_tangentSlice ψ η μ hμ p hreg
  obtain ⟨P,hP,hPA,hK⟩ := exists_nativeAmbientSliceProjection ψ η μ hμ p N hC hN
  obtain ⟨C,_⟩ := exists_nativeFiniteEquivariantChart ψ p
  obtain ⟨e₀,he₀,_,_,he₀Eq,_,_,_,_,_,hOnly⟩ :=
    exists_nativeIdentifyingGaugeSlice_of_projection ψ η μ hμ p hreg C P hP hPA
  obtain ⟨_,c,_,hc,hc0,_,hcEq,hcS,hcI,hcSrc,hcFor,_,hcInv⟩ :=
    exists_nativeEquivariantMomentCutChart ψ η μ hμ p hreg C P hP hPA
  have hO := (moment_surjective_iff_orbit_injective ψ η μ hμ p).mp hreg
  obtain ⟨U,hU,hpU,γ,hγ,hγ0,hγ1⟩ := exists_nativeLocalGaugeCorrection ψ p C P hP hO
  let K := momentCutKernel μ p P
  let F₀ := F × (orbitLinear ψ p).range
  let Z := F₀ × K
  let A := momentCutTangent ψ η μ hμ p P hPA
  let v₀ : F₀ := (μ p,0)
  let a : K → Z := fun v ↦ (v₀,v)
  let W : Set K := a ⁻¹' (c.target ∩ c.symm ⁻¹' (e₀.source ∩ U))
  have hW : IsOpen W := (c.isOpen_inter_preimage_symm (e₀.open_source.inter hU)).preimage
    (continuous_const.prodMk continuous_id)
  have hW0 : (0 : K) ∈ W := by
    have hT : (v₀,(0 : K)) ∈ c.target := hc0 ▸ c.map_source hc
    have hB : c.symm (v₀,(0 : K)) = p := by rw [← hc0,c.left_inv hc]
    refine ⟨hT,?_⟩
    change c.symm (v₀,(0 : K)) ∈ e₀.source ∩ U
    rw [hB]
    exact ⟨he₀,hpU⟩
  obtain ⟨δ,hδ,hBo,hB0,hBW,hBInv⟩ := exists_finiteAveragedDisk A toEuclidean
    (momentCutTangent_one ψ η μ hμ p P hPA) (momentCutTangent_mul ψ η μ hμ p P hPA)
    W (hW.mem_nhds hW0)
  let B : Set K := {v | finiteAveragedInner A toEuclidean v v < δ}
  let S : Set X := {x | x.val ∈ c.source ∧ (c x.val).1 = v₀ ∧ (c x.val).2 ∈ B}
  letI := nativeModelDiskAction A (momentCutTangent_one ψ η μ hμ p P hPA)
    (momentCutTangent_mul ψ η μ hμ p P hPA) B hBInv
  have hPos (v : K) (hv : v ∈ B) : (v₀,v) ∈ c.target := (hBW hv).1
  have hLev (v : K) (hv : v ∈ B) : μ (c.symm (v₀,v)) = μ p := by
    have he := hcEq _ (c.map_target (hPos v hv))
    rw [c.right_inv (hPos v hv)] at he
    exact (congrArg (fun z : Z ↦ z.1.1) he).symm
  have hFace (x : X) (hx : x ∈ S) : c.symm (v₀,(c x.val).2) = x.val := by
    have hp : (v₀,(c x.val).2) = c x.val := Prod.ext hx.2.1.symm rfl
    exact (congrArg c.symm hp).trans (c.left_inv hx.1)
  have hSU (x : X) (hx : x ∈ S) : x.val ∈ e₀.source ∩ U := by
    have hh := (hBW hx.2.2).2
    change c.symm (v₀,(c x.val).2) ∈ e₀.source ∩ U at hh
    rwa [hFace x hx] at hh
  have hgauge (x : X) (hx : x ∈ S) : P (C.map x.val) = 0 :=
    congrArg Prod.snd ((congrArg Prod.fst (hcEq _ hx.1)).symm.trans hx.2.1)
  have hSInv (h : H) : MapsTo ((h : G) • ·) S S := by
    intro x hx
    refine ⟨hcSrc h hx.1,?_⟩
    change (c (ψ.action h.val x.val)).1 = v₀ ∧ (c (ψ.action h.val x.val)).2 ∈ B
    rw [hcFor h x.val hx.1]
    exact ⟨hx.2.1,hBInv h hx.2.2⟩
  letI := sliceRestrictedAction H S hSInv
  let e := nativeDiskFaceHomeomorph c μ (μ p) v₀ B hPos hLev
  have heq (h : H) (v : B) : e (h • v) = h • e v := by
    apply Subtype.ext
    apply Subtype.ext
    change c.symm (v₀,A h v.val) = ψ.action h.val (c.symm (v₀,v.val))
    exact hcInv h (v₀,v.val) (hPos _ v.property)
  have hOnlyS (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (g : G) (hxy : g • x = y) :
      g ∈ H := by
    have hOld (x : X) (hx : x ∈ S) : x.val ∈ e₀.source ∧ (e₀ x.val).1 = v₀ := by
      have he := (hSU x hx).1
      exact ⟨he,(he₀Eq x.val he).trans (Prod.ext x.property (hgauge x hx))⟩
    exact hOnly g x.val y.val (hOld x hx) (hOld y hy) (congrArg Subtype.val hxy)
  let O : Set M := c.source ∩ (fun x : M ↦ (c x).2) ⁻¹' B
  have hO' : IsOpen O := c.continuousOn.snd.isOpen_inter_preimage c.open_source hBo
  let t : M → M := fun x ↦ ψ.action (γ x) x
  have ht : ContinuousOn t U := ψ.smooth.continuous.comp_continuousOn (hγ.prodMk continuousOn_id)
  let V₀ : Set M := U ∩ t ⁻¹' O
  let V : Set X := Subtype.val ⁻¹' V₀
  have hV : IsOpen V := (ht.isOpen_inter_preimage hU hO').preimage continuous_subtype_val
  have hFix (x : X) (hx : x ∈ S) : γ x.val = 1 := hγ1 x.val (hSU x hx).2 (hgauge x hx)
  have hSV : S ⊆ V := by
    intro x hx
    refine ⟨(hSU x hx).2,?_⟩
    change ψ.action (γ x.val) x.val ∈ O
    rw [hFix x hx,ψ.one]
    exact ⟨hx.1,hx.2.2⟩
  let z : V → X := fun x ↦ γ x.val.val • x.val
  have hzS (x : V) : z x ∈ S := by
    have hv : x.val.val ∈ V₀ := x.property
    have htO : (z x).val ∈ O := hv.2
    have hP₀ : P (C.map (z x).val) = 0 := hγ0 _ hv.1
    have hEq : (c (z x).val).1 = v₀ := (congrArg Prod.fst (hcEq _ htO.1)).trans
      (Prod.ext (z x).property hP₀)
    exact ⟨htO.1,hEq,htO.2⟩
  let r : V → S := fun x ↦ ⟨z x,hzS x⟩
  have hCγ : Continuous (fun x : V ↦ γ x.val.val) := hγ.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) (fun x ↦ x.property.1)
  have hCr : Continuous r := (hCγ.smul continuous_subtype_val).subtype_mk _
  have hRx (x : S) : (r ⟨x.val,hSV x.property⟩).val = x.val := by
    change γ x.val.val • x.val = x.val
    rw [hFix x.val x.property,one_smul]
  have hrOrb (x : V) : ∃ g : G, g • x.val = (r x).val := ⟨γ x.val.val,rfl⟩
  obtain ⟨j,hj,hjEq⟩ :=
    exists_sliceQuotient_openEmbedding H S hSInv hOnlyS V hV hSV r hCr hRx hrOrb
  let es := hj.toIsEmbedding.toHomeomorph
  let eb := (equivariantOrbitQuotientHomeomorph e heq).trans es
  obtain ⟨hFwd,hBwd⟩ := nativeDiskFace_smooth c hcS hcI v₀ B hPos
  refine ⟨N,P,hC,momentCutKernel_eq_image_of_transverse μ p P N hK,hPA,
    δ,c,hδ,hc,hc0,hBo,hB0,hFwd,hBwd,hBInv,hSInv,e,fun _ ↦ rfl,
    fun _ ↦ rfl,heq,
    range j,hj.isOpen_range,?_,es,eb,hjEq,?_⟩
  · let x : S := ⟨⟨p,rfl⟩,hc,congrArg Prod.fst hc0,by
      have h := congrArg Prod.snd hc0
      change (c p).2 ∈ B
      rw [h]
      exact hB0⟩
    exact ⟨_,hjEq x⟩
  · intro v
    change es (equivariantOrbitQuotientHomeomorph e heq
      (Quotient.mk (MulAction.orbitRel H B) v)) = _
    rw [equivariantOrbitQuotientHomeomorph_mk]

end CannasHarness.Smooth.Ch24FiniteSlice
