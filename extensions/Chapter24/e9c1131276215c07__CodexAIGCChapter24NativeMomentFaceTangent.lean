import CannasHarness.CodexAIGCChapter24NativeRegularAtlasDimension

/-! The actual cut chart of the finite-stabilizer atlas, with only the
moment coordinate fixed, parametrizes its literal level face. The
image of the genuine derivative is exactly the actual moment kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ} {p : M}
  {P : E →L[ℝ] (orbitLinear ψ p).range}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

local notation "F" => (D →L[ℝ] ℝ)
local notation "Iₑ" => 𝓘(ℝ,E)

/-- A smooth parametrization in a literal level has derivative in the
actual moment kernel, by differentiating its exact constant value. -/
theorem momentLinear_mfderiv_eq_zero_of_level
    (hμ : IsMomentMap ψ η μ)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → M) (U : Set A) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,A) Iₑ ∞ f U) (ξ : F)
    (hlev : ∀ a ∈ U, μ (f a) = ξ) (a : A) (ha : a ∈ U) (u : A) :
    momentLinear (E := E) μ (f a) (mfderiv 𝓘(ℝ,A) Iₑ f a u) = 0 := by
  have he : μ ∘ f =ᶠ[𝓝 a] fun _ : A ↦ ξ := by
    filter_upwards [hU.mem_nhds ha] with b hb
    exact hlev b hb
  have hzero : (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,F) (μ ∘ f) a : A →L[ℝ] F) = 0 :=
    (he.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ,F))).trans mfderiv_const
  have hf' := (hf a ha).contMDiffAt (hU.mem_nhds ha)
  have hc := mfderiv_comp_apply a
    (hμ.smooth.mdifferentiableAt (by simp)) (hf'.mdifferentiableAt (by simp)) u
  exact hc.symm.trans (congrArg (fun L : A →L[ℝ] F ↦ L u) hzero)

/-- The actual moment-level face in the verified cut chart.  The
coordinates not fixed include both the gauge block and the transverse
disk block, so this is the full local level, not just its small slice. -/
def NativeSmoothOverlapDisk.levelFace
    (S : NativeSmoothOverlapDisk ψ μ p P K) (ξ : F)
    (v : (orbitLinear ψ p).range × K) : M :=
  S.cut.symm ((ξ,v.1),v.2)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- At every point of the genuine cut chart, the explicit level face
is a smooth local parametrization of the literal level. Its derivative
is injective with range equal to the actual dμ kernel. -/
theorem NativeSmoothOverlapDisk.levelFace_tangent
    (S : NativeSmoothOverlapDisk ψ μ p P K)
    (x : M) (hx : x ∈ S.cut.source) :
    let O := (orbitLinear ψ p).range
    let u₀ : O × K := ((S.cut x).1.2,(S.cut x).2)
    let f := S.levelFace (μ x)
    ∃ V : Set (O × K), IsOpen V ∧ u₀ ∈ V ∧ f u₀ = x ∧
      ContMDiffOn 𝓘(ℝ,O × K) Iₑ ∞ f V ∧ InjOn f V ∧
      f '' V = {y ∈ S.cut.source | μ y = μ x} ∧
      Function.Injective (mfderiv 𝓘(ℝ,O × K) Iₑ f u₀) ∧
      (mfderiv 𝓘(ℝ,O × K) Iₑ f u₀).range = momentKernel (E := E) μ x := by
  dsimp only
  let O := (orbitLinear ψ p).range
  let T := O × K
  let Z := (F × O) × K
  let c := S.cut
  let u₀ : T := ((c x).1.2,(c x).2)
  let a : T → Z := fun u ↦ ((μ x,u.1),u.2)
  let f := S.levelFace (μ x)
  let V := a ⁻¹' c.target
  have hcx : (c x).1.1 = μ x := congrArg Prod.fst (S.cut_equations x hx)
  have hax : a u₀ = c x := Prod.ext (Prod.ext hcx.symm rfl) rfl
  have hV₀ : u₀ ∈ V := by
    change a u₀ ∈ c.target
    rw [hax]
    exact c.map_source hx
  have hf₀ : f u₀ = x := (congrArg c.symm hax).trans (c.left_inv hx)
  have ha : ContDiff ℝ ∞ a :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have hV : IsOpen V := c.open_target.preimage ha.continuous
  have hf : ContMDiffOn 𝓘(ℝ,T) Iₑ ∞ f V :=
    S.smooth_inv.comp ha.contMDiff.contMDiffOn (fun _ hv ↦ hv)
  have hfI : InjOn f V := by
    intro u hu v hv huv
    have he : a u = a v := c.symm.injOn hu hv huv
    exact Prod.ext (congrArg (fun z : Z ↦ z.1.2) he) (congrArg (fun z : Z ↦ z.2) he)
  have hfIm : f '' V = {y ∈ c.source | μ y = μ x} := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hy : f u ∈ c.source := c.map_target hu
      refine ⟨hy,?_⟩
      have he := congrArg Prod.fst (S.cut_equations (f u) hy)
      change (c (c.symm (a u))).1.1 = μ (f u) at he
      rw [c.right_inv hu] at he
      exact he.symm
    · intro hy
      let v : T := ((c y).1.2,(c y).2)
      have hy' : (c y).1.1 = μ x := (congrArg Prod.fst (S.cut_equations y hy.1)).trans hy.2
      have hae : a v = c y := Prod.ext (Prod.ext hy'.symm rfl) rfl
      refine ⟨v,?_,?_⟩
      · change a v ∈ c.target
        rw [hae]
        exact c.map_source hy.1
      · exact (congrArg c.symm hae).trans (c.left_inv hy.1)
  let L : T →L[ℝ] Z := ((0 : T →L[ℝ] F).prod (ContinuousLinearMap.fst ℝ O K)).prod
    (ContinuousLinearMap.snd ℝ O K)
  have haD : HasFDerivAt a L u₀ :=
    ((hasFDerivAt_const (μ x) u₀).prodMk (ContinuousLinearMap.fst ℝ O K).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ O K).hasFDerivAt
  have hC : c.MDifferentiable Iₑ 𝓘(ℝ,Z) :=
    ⟨S.smooth_cut.mdifferentiableOn (by simp),S.smooth_inv.mdifferentiableOn (by simp)⟩
  let A : E ≃L[ℝ] Z := hC.mfderiv hx
  have hCi : HasMFDerivAt 𝓘(ℝ,Z) Iₑ c.symm (a u₀) (A.symm : Z →L[ℝ] E) := by
    rw [hax]
    exact (hC.mdifferentiableAt_symm (c.map_source hx)).hasMFDerivAt
  have hfD : HasMFDerivAt 𝓘(ℝ,T) Iₑ f u₀ ((A.symm : Z →L[ℝ] E).comp L) :=
    hCi.comp u₀ haD.hasMFDerivAt
  have hpres : ∀ v : E, momentLinear (E := E) μ x v = (A v).1.1 := by
    let B := (ContinuousLinearMap.fst ℝ F O).comp (ContinuousLinearMap.fst ℝ (F × O) K)
    have he : μ =ᶠ[𝓝 x] B ∘ c := by
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      exact (congrArg Prod.fst (S.cut_equations y hy)).symm
    have hd : HasMFDerivAt Iₑ 𝓘(ℝ,Z) c x (A : E →L[ℝ] Z) :=
      (hC.mdifferentiableAt hx).hasMFDerivAt
    have hBC : HasMFDerivAt Iₑ 𝓘(ℝ,F) (B ∘ c) x (B.comp (A : E →L[ℝ] Z)) :=
      B.hasFDerivAt.hasMFDerivAt.comp x hd
    have hEq := (he.mfderiv_eq (I := Iₑ) (I' := 𝓘(ℝ,F))).trans hBC.mfderiv
    intro v
    exact congrArg (fun C : E →L[ℝ] F ↦ C v) hEq
  refine ⟨V,hV,hV₀,hf₀,hf,hfI,hfIm,?_,?_⟩
  · intro u v huv
    change mfderiv 𝓘(ℝ,T) Iₑ f u₀ u = mfderiv 𝓘(ℝ,T) Iₑ f u₀ v at huv
    rw [hfD.mfderiv] at huv
    have hL : L u = L v := A.symm.injective huv
    exact Prod.ext (congrArg (fun z : Z ↦ z.1.2) hL) (congrArg (fun z : Z ↦ z.2) hL)
  · ext w
    constructor
    · rintro ⟨u,rfl⟩
      change momentLinear (E := E) μ x (mfderiv 𝓘(ℝ,T) Iₑ f u₀ u) = 0
      rw [hpres,hfD.mfderiv]
      change (A (A.symm (L u))).1.1 = 0
      rw [A.apply_symm_apply]
      rfl
    · intro hw
      have hz : (A w).1.1 = 0 := (hpres w).symm.trans hw
      let u : T := ((A w).1.2,(A w).2)
      refine ⟨u,?_⟩
      change mfderiv 𝓘(ℝ,T) Iₑ f u₀ u = w
      rw [hfD.mfderiv]
      change A.symm (L u) = w
      have he : L u = A w := Prod.ext (Prod.ext hz.symm rfl) rfl
      rw [he,A.symm_apply_apply]

end CannasHarness.Smooth.Ch24FiniteSlice
