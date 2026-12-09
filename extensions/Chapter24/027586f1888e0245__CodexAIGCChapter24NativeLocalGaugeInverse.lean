import CannasHarness.CodexAIGCChapter24NativeGauge

/-! Cannas da Silva §24.5, frozen p.158:b004: solve the actual local
gauge equation by two-sided inversion, with a continuous choice of
translating element fixing every nearby point already on gauge zero. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

section ManifoldInverse

variable {H K X Y : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace K Y]

/-- The ordinary IFT applied in the actual charts installs a two-sided
open partial homeomorphism for a manifold map whose differential at the
center is bijective. The partial homeomorphism agrees with that map. -/
theorem exists_openPartialHomeomorph_of_bijective_mfderiv
    {f : X → Y} {p : X} (hf : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,K) ∞ f p)
    (hB : Function.Bijective (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,K) f p)) :
    ∃ e : OpenPartialHomeomorph X Y, p ∈ e.source ∧ EqOn e f e.source := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  let c := chartAt H p
  let b := chartAt K (f p)
  let u := c p
  let F := writtenInExtChartAt 𝓘(ℝ,H) 𝓘(ℝ,K) p f
  have hR : range 𝓘(ℝ,H) = univ := by rw [modelWithCornersSelf_coe,range_id]
  have hF : ContDiffAt ℝ ∞ F u := by
    have h := (contMDiffAt_iff.mp hf).2
    change ContDiffWithinAt ℝ ∞ F (range 𝓘(ℝ,H)) u at h
    rwa [hR,contDiffWithinAt_univ] at h
  have hNative : (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,K) f p : H →L[ℝ] K) = fderiv ℝ F u := by
    unfold mfderiv
    rw [if_pos (hf.mdifferentiableAt (by simp)),hR,fderivWithin_univ]
    rfl
  have hF' : Function.Bijective (fderiv ℝ F u) := hNative ▸ hB
  let T₀ : H ≃ₗ[ℝ] K := LinearEquiv.ofBijective (fderiv ℝ F u).toLinearMap hF'
  let T : H ≃L[ℝ] K := T₀.toContinuousLinearEquiv
  have hD : HasFDerivAt F (T : H →L[ℝ] K) u :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let d := hF.toOpenPartialHomeomorph F hD hn
  have hdU : u ∈ d.source := hF.mem_toOpenPartialHomeomorph_source hD hn
  have hcd : p ∈ c.source := mem_chart_source H p
  have hbd : f p ∈ b.source := mem_chart_source K (f p)
  have hEval (x : X) (hx : x ∈ c.source) : d (c x) = b (f x) := by
    change b (f (c.symm (c x))) = b (f x)
    rw [c.left_inv hx]
  let e := (c.trans d).trans b.symm
  have hpE : p ∈ e.source := by
    refine ⟨⟨hcd,hdU⟩,?_⟩
    change d (c p) ∈ b.target
    rw [hEval p hcd]
    exact b.map_source hbd
  let U := interior (f ⁻¹' b.source)
  have hpU : p ∈ U := mem_interior_iff_mem_nhds.mpr (hf.continuousAt (b.open_source.mem_nhds hbd))
  refine ⟨e.restrOpen U isOpen_interior,⟨hpE,hpU⟩,?_⟩
  intro x hx
  have hXc : x ∈ c.source := hx.1.1.1
  have hXb : f x ∈ b.source := interior_subset (s := f ⁻¹' b.source) hx.2
  change b.symm (d (c x)) = f x
  rw [hEval x hXc,b.left_inv hXb]

end ManifoldInverse

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A continuous local transporter into the exact zero set, obtained
from the inverse of the genuine gauge map. It equals the identity on the
points already satisfying the exact gauge equation. -/
theorem exists_nativeLocalGaugeCorrection
    (ψ : SmoothAction D G E M) (p : M)
    (C : NativeFiniteEquivariantChart ψ p) (P : E →L[ℝ] (orbitLinear ψ p).range)
    (hP : ∀ o : (orbitLinear ψ p).range, P o.val = o)
    (hO : Function.Injective (orbitLinear ψ p)) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ γ : M → G, ContinuousOn γ U ∧
      (∀ x ∈ U, P (C.map (ψ.action (γ x) x)) = 0) ∧
      (∀ x ∈ U, P (C.map x) = 0 → γ x = 1) := by
  let O := (orbitLinear ψ p).range
  have hs := nativeGauge_smoothAt ψ p C P
  have hB := nativeGauge_mfderiv_bijective ψ p C P hP hO
  letI : ChartedSpace (D × E) (G × M) :=
    (inferInstance : ChartedSpace (ModelProd D E) (G × M))
  letI : ChartedSpace (O × E) (O × M) :=
    (inferInstance : ChartedSpace (ModelProd O E) (O × M))
  rw [← modelWithCornersSelf_prod,← modelWithCornersSelf_prod] at hs hB
  obtain ⟨d,hd,hde⟩ := exists_openPartialHomeomorph_of_bijective_mfderiv hs hB
  have hpD : d (1,p) = ((0 : O),p) := (hde hd).trans (nativeGauge_at_center ψ p C P)
  let top : M → O × M := fun x ↦ (0,x)
  let bot : M → G × M := fun x ↦ (1,x)
  have ht : Continuous top := continuous_const.prodMk continuous_id
  have hb : Continuous bot := continuous_const.prodMk continuous_id
  let U := top ⁻¹' d.target ∩ bot ⁻¹' d.source
  have hU : IsOpen U := (d.open_target.preimage ht).inter (d.open_source.preimage hb)
  have hpU : p ∈ U := by
    refine ⟨?_,hd⟩
    change ((0 : O),p) ∈ d.target
    rw [← hpD]
    exact d.map_source hd
  let γ := fun x : M ↦ (d.symm (top x)).1
  have hγ : ContinuousOn γ U := (d.continuousOn_symm.comp ht.continuousOn
    (fun _ hx ↦ hx.1)).fst
  refine ⟨U,hU,hpU,γ,hγ,?_,?_⟩
  · intro x hx
    let v := d.symm (top x)
    have hV : v ∈ d.source := d.map_target hx.1
    have hEq : nativeGauge ψ p C P v = top x :=
      (hde hV).symm.trans (d.right_inv hx.1)
    have hX : v.2 = x := congrArg Prod.snd hEq
    have h₀ : P (C.map (ψ.action v.1 v.2)) = 0 := congrArg Prod.fst hEq
    change P (C.map (ψ.action v.1 x)) = 0
    rwa [hX] at h₀
  · intro x hx hX
    have hEq : d (bot x) = top x := by
      rw [hde hx.2]
      change (P (C.map (ψ.action 1 x)),x) = (0,x)
      rw [ψ.one,hX]
    have h := d.left_inv hx.2
    rw [hEq] at h
    exact congrArg Prod.fst h

end CannasHarness.Smooth.Ch24FiniteSlice
