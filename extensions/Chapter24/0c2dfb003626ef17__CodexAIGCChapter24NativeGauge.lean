import CannasHarness.CodexAIGCChapter24NativeRegularSliceChart

/-! Cannas da Silva §24.5, frozen p.158:b004: the genuine orbit action
in the finite-equivariant chart is transverse to its normalized
gauge-zero set, uniformly in the starting point. -/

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
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "Iᴅ" => 𝓘(ℝ,D)
local notation "Iₑ" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- The genuine gauge map records both the orbit coordinate of the
translated point and the unchanged starting point. -/
def nativeGauge (ψ : SmoothAction D G E M) (p : M) (C : NativeFiniteEquivariantChart ψ p)
    {O : Submodule ℝ E} (P : E →L[ℝ] O) (v : G × M) : O × M :=
  (P (C.map (ψ.action v.1 v.2)), v.2)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem nativeGauge_at_center (ψ : SmoothAction D G E M) (p : M)
    (C : NativeFiniteEquivariantChart ψ p) {O : Submodule ℝ E} (P : E →L[ℝ] O) :
    nativeGauge ψ p C P (1,p) = (0,p) := by
  simp only [nativeGauge, ψ.one, C.at_center, map_zero]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem nativeGauge_smoothAt (ψ : SmoothAction D G E M) (p : M)
    (C : NativeFiniteEquivariantChart ψ p) {O : Submodule ℝ E} (P : E →L[ℝ] O) :
    ContMDiffAt (Iᴅ.prod Iₑ) (𝓘(ℝ,O).prod Iₑ) ∞ (nativeGauge ψ p C P) (1,p) := by
  have hC₀ := (C.smooth p C.mem_source).contMDiffAt (C.map.open_source.mem_nhds C.mem_source)
  have hC : ContMDiffAt Iₑ Iₑ ∞ C.map (ψ.action 1 p) := (ψ.one p).symm ▸ hC₀
  have hCP := P.contDiff.contMDiff.contMDiffAt.comp (ψ.action 1 p) hC
  exact (hCP.comp (1,p) ψ.smooth.contMDiffAt).prodMk contMDiffAt_snd

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- The derivative really is block triangular, with the orbit
differential in the first block, and identity in the second. -/
theorem nativeGauge_mfderiv_apply (ψ : SmoothAction D G E M) (p : M)
    (C : NativeFiniteEquivariantChart ψ p) {O : Submodule ℝ E} (P : E →L[ℝ] O)
    (v : D × E) :
    mfderiv (Iᴅ.prod Iₑ) (𝓘(ℝ,O).prod Iₑ) (nativeGauge ψ p C P) (1,p) v =
      (P (orbitLinear ψ p v.1) + P v.2,v.2) := by
  let a : G × M → M := fun q ↦ ψ.action q.1 q.2
  let d : M → O := P ∘ C.map
  have hd : HasMFDerivAt Iₑ 𝓘(ℝ,O) d p P := by
    have h := P.hasFDerivAt.hasMFDerivAt.comp p C.derivative
    change HasMFDerivAt Iₑ 𝓘(ℝ,O) d p (P.comp (ContinuousLinearMap.id ℝ E)) at h
    have he : P.comp (ContinuousLinearMap.id ℝ E) = P := ContinuousLinearMap.comp_id P
    exact (congrArg (fun L : E →L[ℝ] O ↦ HasMFDerivAt Iₑ 𝓘(ℝ,O) d p L) he).mp h
  have ha : MDifferentiableAt (Iᴅ.prod Iₑ) Iₑ a (1,p) :=
    ψ.smooth.mdifferentiableAt (by simp)
  have hBase : a (1,p) = p := ψ.one p
  have hd' : HasMFDerivAt Iₑ 𝓘(ℝ,O) d (a (1,p)) P := hBase.symm ▸ hd
  have hComp : HasMFDerivAt (Iᴅ.prod Iₑ) 𝓘(ℝ,O) (d ∘ a) (1,p)
      (P.comp (mfderiv (Iᴅ.prod Iₑ) Iₑ a (1,p))) := hd'.comp (1,p) ha.hasMFDerivAt
  have hS : MDifferentiableAt (Iᴅ.prod Iₑ) Iₑ (Prod.snd : G × M → M) (1,p) :=
    mdifferentiableAt_snd
  have hPair : (mfderiv (Iᴅ.prod Iₑ) (𝓘(ℝ,O).prod Iₑ)
      (nativeGauge ψ p C P) (1,p) : (D × E) →L[ℝ] (O × E)) =
      (P.comp (mfderiv (Iᴅ.prod Iₑ) Iₑ a (1,p))).prod
        (ContinuousLinearMap.snd ℝ D E) :=
    (mfderiv_prodMk hComp.mdifferentiableAt hS).trans
      (congrArg₂ (fun l r ↦ ContinuousLinearMap.prod l r) hComp.mfderiv mfderiv_snd)
  have hDA := mfderiv_prod_eq_add_apply (v := v) ha
  have he : (fun x : M ↦ a (1,x)) = id := funext ψ.one
  have hId : (mfderiv Iₑ Iₑ id p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := mfderiv_id
  have hD : (mfderiv (Iᴅ.prod Iₑ) Iₑ a (1,p) : D × E →L[ℝ] E) v =
      orbitLinear ψ p v.1 + v.2 := by
    rw [he] at hDA
    exact hDA.trans (congrArg (fun L : E →L[ℝ] E ↦ orbitLinear ψ p v.1 + L v.2) hId)
  calc
    _ = (P ((mfderiv (Iᴅ.prod Iₑ) Iₑ a (1,p) : D × E →L[ℝ] E) v),v.2) :=
      congrArg (fun L : (D × E) →L[ℝ] (O × E) ↦ L v) hPair
    _ = _ := by rw [hD,map_add]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- The native gauge derivative is bijective exactly as the prescribed
orbit retraction makes it: first fix the unchanged tangent of the
starting point, then solve uniquely in the orbit variable. -/
theorem nativeGauge_mfderiv_bijective (ψ : SmoothAction D G E M) (p : M)
    (C : NativeFiniteEquivariantChart ψ p) (P : E →L[ℝ] (orbitLinear ψ p).range)
    (hP : ∀ o : (orbitLinear ψ p).range, P o.val = o)
    (hO : Function.Injective (orbitLinear ψ p)) :
    Function.Bijective (mfderiv (Iᴅ.prod Iₑ) (𝓘(ℝ,(orbitLinear ψ p).range).prod Iₑ)
      (nativeGauge ψ p C P) (1,p)) := by
  constructor
  · intro v w h
    rw [nativeGauge_mfderiv_apply,nativeGauge_mfderiv_apply] at h
    have h₂ := congrArg Prod.snd h
    have h₁ := congrArg Prod.fst h
    change v.2 = w.2 at h₂
    change P (orbitLinear ψ p v.1) + P v.2 = P (orbitLinear ψ p w.1) + P w.2 at h₁
    rw [h₂] at h₁
    have hEq := add_right_cancel h₁
    let v₁ : (orbitLinear ψ p).range := ⟨orbitLinear ψ p v.1,⟨v.1,rfl⟩⟩
    let w₁ : (orbitLinear ψ p).range := ⟨orbitLinear ψ p w.1,⟨w.1,rfl⟩⟩
    change P v₁.val = P w₁.val at hEq
    rw [hP,hP] at hEq
    exact Prod.ext (hO (congrArg Subtype.val hEq)) h₂
  · intro w
    let o : (orbitLinear ψ p).range := w.1 - P w.2
    obtain ⟨v,hv⟩ := o.property
    refine ⟨(v,w.2),?_⟩
    rw [nativeGauge_mfderiv_apply]
    change (P (orbitLinear ψ p v) + P w.2,w.2) = w
    rw [hv,hP]
    exact Prod.ext (sub_add_cancel w.1 (P w.2)) rfl

/-- A uniform pair of open neighborhoods on which the genuine gauge
map is injective. This is an application of the actual finite
dimensional IFT, via the previously proved local injectivity lemma. -/
theorem exists_nativeGauge_injOn_open_rectangle
    (ψ : SmoothAction D G E M) (p : M)
    (C : NativeFiniteEquivariantChart ψ p) (P : E →L[ℝ] (orbitLinear ψ p).range)
    (hP : ∀ o : (orbitLinear ψ p).range, P o.val = o)
    (hO : Function.Injective (orbitLinear ψ p)) :
    ∃ N : Set G, ∃ U : Set M, IsOpen N ∧ (1 : G) ∈ N ∧
      IsOpen U ∧ p ∈ U ∧ InjOn (nativeGauge ψ p C P) (N ×ˢ U) := by
  have hs := nativeGauge_smoothAt ψ p C P
  have hb := nativeGauge_mfderiv_bijective ψ p C P hP hO
  letI : ChartedSpace (D × E) (G × M) :=
    (inferInstance : ChartedSpace (ModelProd D E) (G × M))
  letI : ChartedSpace ((orbitLinear ψ p).range × E) ((orbitLinear ψ p).range × M) :=
    (inferInstance : ChartedSpace (ModelProd (orbitLinear ψ p).range E) ((orbitLinear ψ p).range × M))
  rw [← modelWithCornersSelf_prod,← modelWithCornersSelf_prod] at hs hb
  obtain ⟨W,hWo,hW,hI⟩ := exists_open_injOn_of_injective_mfderiv hs hb.1
  have hNhds := hWo.mem_nhds hW
  rw [nhds_prod_eq] at hNhds
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hNhds
  obtain ⟨A',hA's,hA'o,h1⟩ := mem_nhds_iff.mp hA
  obtain ⟨B',hB's,hB'o,hp⟩ := mem_nhds_iff.mp hB
  exact ⟨A',B',hA'o,h1,hB'o,hp,hI.mono
    (fun q hq ↦ hAB ⟨hA's hq.1,hB's hq.2⟩)⟩

/-- No sufficiently small nonidentity element can map between two
points of the actual gauge-zero set near (p). -/
theorem exists_nativeGauge_no_small_motion
    (ψ : SmoothAction D G E M) (p : M)
    (C : NativeFiniteEquivariantChart ψ p) (P : E →L[ℝ] (orbitLinear ψ p).range)
    (hP : ∀ o : (orbitLinear ψ p).range, P o.val = o)
    (hO : Function.Injective (orbitLinear ψ p)) :
    ∃ N : Set G, ∃ U : Set M, IsOpen N ∧ (1 : G) ∈ N ∧
      IsOpen U ∧ p ∈ U ∧
      ∀ g ∈ N, ∀ x ∈ U, ∀ y : M,
        P (C.map x) = 0 → P (C.map y) = 0 → ψ.action g x = y → g = 1 := by
  obtain ⟨N,U,hNo,hN,hUo,hU,hI⟩ := exists_nativeGauge_injOn_open_rectangle ψ p C P hP hO
  refine ⟨N,U,hNo,hN,hUo,hU,?_⟩
  intro g hg x hx y hCx hCy hxy
  have he : nativeGauge ψ p C P (g,x) = nativeGauge ψ p C P (1,x) := by
    simp only [nativeGauge,hxy,ψ.one,hCx,hCy]
  exact congrArg Prod.fst (hI ⟨hg,hx⟩ ⟨hN,hx⟩ he)

end CannasHarness.Smooth.Ch24FiniteSlice
