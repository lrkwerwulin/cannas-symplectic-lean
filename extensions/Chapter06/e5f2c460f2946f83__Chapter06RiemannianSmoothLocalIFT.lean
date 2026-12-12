import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A local inverse of a smooth map is genuinely smooth throughout
one open target after cutting down to invertible derivatives.
Unlike selecting a finite-order neighborhood, this yields a single
partial diffeomorphism in the original smooth manifold atlas. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The specified function, with an invertible full derivative at the
point, gives a smooth open partial diffeomorphism, with a genuine
smooth inverse on its entire restricted target. -/
theorem real_smooth_ift_on_open {U : Set F} (hU : IsOpen U) {f : F → E}
    (hf : ContDiffOn ℝ ∞ f U) {a : F} (ha : a ∈ U)
    (hD : (fderiv ℝ f a).IsInvertible) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,E) F E ∞,
      a ∈ e.source ∧ e.source ⊆ U ∧ (e.toFun = f) := by
  obtain ⟨L,hL⟩ := hD
  have h := hf.contDiffAt (hU.mem_nhds ha)
  have hDer : HasFDerivAt f (L : F →L[ℝ] E) a := by
    rw [hL]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  let e := h.toOpenPartialHomeomorph f hDer (by simp)
  let V := U ∩ (fderiv ℝ f) ⁻¹' range (fun L : F ≃L[ℝ] E => L.toContinuousLinearMap)
  have hFo := hf.continuousOn_fderiv_of_isOpen hU (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  have hVo : IsOpen V := hFo.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have hVa : a ∈ V := ⟨ha,⟨L,hL⟩⟩
  let k := e.restrOpen V hVo
  have hKe : (k : F → E) = f := rfl
  have hKsub : k.source ⊆ U := fun _ hz => hz.2.1
  have hKs : ContDiffOn ℝ ∞ k k.source := by rw [hKe]; exact hf.mono hKsub
  have hKt : ContDiffOn ℝ ∞ k.symm k.target := by
    intro y hy
    have hz : k.symm y ∈ k.source := k.map_target hy
    obtain ⟨L',hL'⟩ := hz.2.2
    have hd : ContDiffAt ℝ ∞ k (k.symm y) := hKs.contDiffAt (k.open_source.mem_nhds hz)
    have hp : HasFDerivAt k (L' : F →L[ℝ] E) (k.symm y) := by
      have hL'' : (L' : F →L[ℝ] E) = fderiv ℝ f (k.symm y) := hL'
      rw [hL'',← hKe]
      exact (hd.differentiableAt (by simp)).hasFDerivAt
    exact (k.contDiffAt_symm hy hp hd).contDiffWithinAt
  exact ⟨⟨k.toPartialEquiv,k.open_source,k.open_target,hKs.contMDiffOn,hKt.contMDiffOn⟩,
    ⟨h.mem_toOpenPartialHomeomorph_source hDer (by simp),hVa⟩,hKsub,rfl⟩

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]

omit [CompleteSpace F] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] in
def real_chart_partialDiffeomorph (a : X) :
    PartialDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) X F ∞ where
  toPartialEquiv := extChartAt 𝓘(ℝ,F) a
  open_source := isOpen_extChartAt_source a
  open_target := isOpen_extChartAt_target a
  contMDiffOn_toFun := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓘(ℝ,F)) (x := a) (n := ∞)
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ,F)) (n := ∞) a

/-- The coordinate derivative criterion for a real smooth local
diffeomorphism on a native manifold chart, on a genuinely open
source domain. -/
theorem real_manifold_localDiffeomorph_from_chart (f : X → Y) {U : Set X} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f U) {a : X} (ha : a ∈ U)
    (hD : (fderiv ℝ ((extChartAt 𝓘(ℝ,E) (f a)) ∘ f ∘
      (extChartAt 𝓘(ℝ,F) a).symm) (extChartAt 𝓘(ℝ,F) a a)).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f a := by
  let c := real_chart_partialDiffeomorph (F := F) a
  let b := real_chart_partialDiffeomorph (F := E) (f a)
  let P := U ∩ f ⁻¹' b.source
  let W := c.target ∩ c.symm ⁻¹' P
  let φ : F → E := b ∘ f ∘ c.symm
  have hcs : a ∈ c.source := mem_extChartAt_source a
  have hbs : f a ∈ b.source := mem_extChartAt_source (f a)
  have hPo : IsOpen P := hf.continuousOn.isOpen_inter_preimage hU b.open_source
  have hWo : IsOpen W :=
    c.symm.contMDiffOn.continuousOn.isOpen_inter_preimage c.open_target hPo
  have hWa : c a ∈ W := by
    refine ⟨c.toPartialEquiv.map_source hcs,?_⟩
    change c.symm (c a) ∈ P
    rw [show c.symm.toPartialEquiv (c.toPartialEquiv a) = a from c.toPartialEquiv.left_inv hcs]
    exact ⟨ha,hbs⟩
  have hsmC := c.symm.contMDiffOn.mono (show W ⊆ c.target from inter_subset_left)
  have hsmF := (hf.comp hsmC (fun x hx => hx.2.1))
  have hsm : ContDiffOn ℝ ∞ φ W :=
    (b.contMDiffOn.comp hsmF (fun x hx => hx.2.2)).contDiffOn
  obtain ⟨e,hes,heU,he⟩ := real_smooth_ift_on_open hWo hsm hWa hD
  let A := c.trans (e.trans b.symm)
  have hEA (x : e.source) : e x ∈ b.target := by
    have h := heU x.prop
    have heq : e x = b (f (c.symm x)) := congrFun he x
    rw [heq]
    exact b.toPartialEquiv.map_source h.2.2
  refine ⟨A,⟨hcs,hes,hEA ⟨c a,hes⟩⟩,?_⟩
  intro x hx
  have hxS : x ∈ c.source := hx.1
  have hxE : c x ∈ e.source := hx.2.1
  have hY : f x ∈ b.source := by
    have h := (heU hxE).2.2
    change f (c.symm (c x)) ∈ b.source at h
    rwa [show c.symm.toPartialEquiv (c.toPartialEquiv x) = x from c.toPartialEquiv.left_inv hxS] at h
  change f x = b.symm (e (c x))
  have h := congrFun he (c x)
  change e (c x) = b (f (c.symm (c x))) at h
  rw [show c.symm.toPartialEquiv (c.toPartialEquiv x) = x from c.toPartialEquiv.left_inv hxS] at h
  rw [h,show b.symm.toPartialEquiv (b.toPartialEquiv (f x)) = f x from b.toPartialEquiv.left_inv hY]

#print axioms real_smooth_ift_on_open
#print axioms real_manifold_localDiffeomorph_from_chart
end CannasHarness.Smooth.Ch06RiemannianCoordinates
