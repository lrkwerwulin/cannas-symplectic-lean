import CannasHarness.CodexAIGCChapter25LocalTestExtension
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! Cannas §25.3 PDF166:b002–003,b008,b010. Smoothness and admissibility of the actual
principal test field, including smoothness of the coefficient adjoint. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function
namespace CannasHarness.Smooth.Ch25Curvature

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

theorem connectionAdjointCLM_contMDiff :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] D) ∞ (adjointCLM (D := D) : G → _) := by
  let C := fun (g x : G) => g*x*g⁻¹
  have hC : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (uncurry C) :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have h1 (g : G) : C g 1 = 1 := by simp [C]
  intro g
  have hd := (hC (g,(1 : G))).mfderiv C (fun _ : G => (1 : G)) contMDiffAt_const
    (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  apply hd.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro k
  symm
  -- In native tangent coordinates at the same base and target point,
  -- the coefficient is unchanged.
  have he : inTangentCoordinates 𝓘(ℝ,D) 𝓘(ℝ,D) (fun _ : G => (1 : G))
      (fun j => C j 1) (fun j => mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (C j) 1) g k =
      adjointCLM (D := D) k := by
    simp only [inTangentCoordinates, h1]
    let e := chartAt D (1 : G)
    have he : (e : G → D) ∘ e.symm =ᶠ[𝓝 (e 1)] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds (e.map_source (mem_chart_source D 1)))
        (fun z hz => e.right_inv hz)
    have hfd : fderiv ℝ ((e : G → D) ∘ e.symm) (e 1) = ContinuousLinearMap.id ℝ D :=
      he.fderiv_eq.trans fderiv_id
    simp [ContinuousLinearMap.inCoordinates, adjointCLM, C, e, hfd]
    rfl
  exact he

open Ch25ConnectionAffine

variable {E M F B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

theorem principalTestOneForm_smooth
    (π : M → B) (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ π)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B)
    (hs : e.source = π ⁻¹' U)
    (he : ContMDiffOn 𝓘(ℝ,E) ((𝓘(ℝ,F)).prod 𝓘(ℝ,D)) ∞ e e.source)
    (b : LieValuedOneForm F B D)
    (hb : ∀ q : B, ContDiffOn ℝ ∞ (b.inChart q) (chartAt F q).target)
    (hsupp : tsupport (show B → F →L[ℝ] D from b) ⊆ U)
    (p : M) :
    ContDiffOn ℝ ∞ ((principalTestOneForm π e b).inChart p) (chartAt E p).target := by
  let c := chartAt E p
  intro y hy
  have hci (t : E) (ht : t ∈ c.target) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (c.symm : E → M) t :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := p) (n := ∞) t ht).contMDiffAt
      (c.open_target.mem_nhds ht)
  let q := π (c.symm y)
  have hbmap (t : E) (ht : t ∈ c.target) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (π ∘ c.symm) t :=
    hπ.contMDiffAt.comp t (hci t ht)
  by_cases hq : q ∈ tsupport (show B → F →L[ℝ] D from b)
  · have hsrc : c.symm y ∈ e.source := by
      rw [hs]; exact hsupp hq
    let d := chartAt F q
    let k : E → F := d ∘ π ∘ c.symm
    let g : E → G := fun t => (e (c.symm t)).2
    let L : E → E →L[ℝ] D := fun t =>
      (adjointCLM (D := D) (g t)).comp ((b.inChart q (k t)).comp (fderiv ℝ k t))
    have hcs : ∀ᶠ t in 𝓝 y, t ∈ c.target ∧ c.symm t ∈ e.source ∧ π (c.symm t) ∈ d.source := by
      filter_upwards [c.open_target.mem_nhds hy,
        (hci y hy).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc),
        (hbmap y hy).continuousAt.preimage_mem_nhds (d.open_source.mem_nhds (mem_chart_source F q))]
        with t ht hs0 hd
      exact ⟨ht,hs0,hd⟩
    have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ g y :=
      contMDiff_snd.contMDiffAt.comp y
        (((he _ hsrc).contMDiffAt (e.open_source.mem_nhds hsrc)).comp y (hci y hy))
    have hk (t : E) (ht : t ∈ c.target) (hd : π (c.symm t) ∈ d.source) :
        ContDiffAt ℝ ∞ k t :=
      (((contMDiffOn_chart (I := 𝓘(ℝ,F)) (x := q) (n := ∞)) _ hd).contMDiffAt
        (d.open_source.mem_nhds hd) |>.comp t (hbmap t ht)).contDiffAt
    have hdy : q ∈ d.source := mem_chart_source F q
    have hk₀ := hk y hy hdy
    have hbc := ((hb q _ (d.map_source hdy)).contDiffAt
      (d.open_target.mem_nhds (d.map_source hdy))).comp y hk₀
    have hL : ContDiffAt ℝ ∞ L y :=
      (connectionAdjointCLM_contMDiff.contMDiffAt.comp y hg).contDiffAt.clm_comp
        (hbc.clm_comp (hk₀.fderiv_right (by simp)))
    apply (hL.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hcs] with t ht
    obtain ⟨ht,he',hds⟩ := ht
    let x := c.symm t
    let z := π x
    let dx : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm t
    let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π x
    let de : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d z
    let di : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d.symm (d z)
    have hid : di.comp de = ContinuousLinearMap.id ℝ F :=
      Ch15ChartNaturality.chartInverse_forwardDeriv q z hds
    have hdc := ((contMDiffOn_chart (I := 𝓘(ℝ,F)) (x := q) (n := ∞)) _ hds).contMDiffAt
      (d.open_source.mem_nhds hds)
    have hK : fderiv ℝ k t = de.comp (dπ.comp dx) := by
      have a₁ := mfderiv_comp t (hdc.mdifferentiableAt (by simp)) ((hbmap t ht).mdifferentiableAt (by simp))
      have a₂ := mfderiv_comp t (hπ.mdifferentiableAt (by simp)) ((hci t ht).mdifferentiableAt (by simp))
      exact (mfderiv_eq_fderiv (f := k) (x := t)).symm.trans
        (a₁.trans (congrArg (fun m : E →L[ℝ] F => de.comp m) a₂))
    have hval : (d.symm (k t) : B) = z := d.left_inv hds
    have htest : (show E →L[ℝ] D from principalTestOneForm π e b x) =
        (adjointCLM (D := D) (e x).2).comp ((b z).comp dπ) := by
      classical
      unfold principalTestOneForm
      rw [if_pos he']
    change (principalTestOneForm π e b x).comp dx = L t
    apply (congrArg (fun a : E →L[ℝ] D => a.comp dx) htest).trans
    have hre : (b.inChart q (k t) : F →L[ℝ] D) = (b z).comp di := by
      unfold LieValuedOneForm.inChart
      change (b (d.symm (k t))).comp (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d.symm (k t)) = _
      exact congrArg (fun u : B => (show F →L[ℝ] D from b u).comp di) hval
    change _ = (adjointCLM (D := D) (e x).2).comp ((b.inChart q (k t)).comp (fderiv ℝ k t))
    rw [hre,hK]
    have hh : di.comp (de.comp (dπ.comp dx)) = dπ.comp dx := by
      rw [← ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.id_comp]
    simp only [ContinuousLinearMap.comp_assoc] at hh ⊢
    rw [hh]
  · apply (contDiffAt_const (c := (0 : E →L[ℝ] D))).contDiffWithinAt.congr_of_eventuallyEq
    · apply Filter.EventuallyEq.filter_mono _ nhdsWithin_le_nhds
      filter_upwards [(hbmap y hy).continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hq)] with t ht
      have hzero : (show F →L[ℝ] D from b (π (c.symm t))) = 0 :=
        Function.notMem_support.mp (fun h => ht (subset_closure h))
      have hr := principalTestOneForm_zero_of_base_eq_zero (E := E) π e
        (show B → F →L[ℝ] D from b) (c.symm t) hzero
      exact (congrArg (fun L : E →L[ℝ] D => L.comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm t : E →L[ℝ] E)) hr).trans
        (ContinuousLinearMap.zero_comp _)
    · have hz : (show F →L[ℝ] D from b q) = 0 :=
        Function.notMem_support.mp (fun h => hq (subset_closure h))
      have hr := principalTestOneForm_zero_of_base_eq_zero (E := E) π e
        (show B → F →L[ℝ] D from b) (c.symm y) hz
      exact (congrArg (fun L : E →L[ℝ] D => L.comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y : E →L[ℝ] E)) hr).trans
        (ContinuousLinearMap.zero_comp _)

/-- A native base coefficient supported in the base patch produces an
actual element of the affine tangent model of connections. -/
def principalTestDifferenceForm
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B)
    (hs : e.source = π ⁻¹' U)
    (he : ContMDiffOn 𝓘(ℝ,E) ((𝓘(ℝ,F)).prod 𝓘(ℝ,D)) ∞ e e.source)
    (hg : ∀ p ∈ e.source, ∀ g : G, (e (ψ.action g p)).2 = g * (e p).2)
    (b : LieValuedOneForm F B D)
    (hb : ∀ q : B, ContDiffOn ℝ ∞ (b.inChart q) (chartAt F q).target)
    (hsupp : tsupport (show B → F →L[ℝ] D from b) ⊆ U) :
    differenceForms ψ := by
  refine ⟨principalTestOneForm π e b, ?_⟩
  exact ⟨principalTestOneForm_smooth π hπ.projection_smooth e U hs he b hb hsupp,
    principalTestOneForm_equivariant ψ π hπ e U hs hg b,
    (horizontal_iff_vanishes_on_vertical ψ π hπ (principalTestOneForm π e b)).mpr
      (principalTestOneForm_horizontal π e b)⟩

#print axioms principalTestDifferenceForm
#print axioms principalTestOneForm_smooth
#print axioms connectionAdjointCLM_contMDiff
end CannasHarness.Smooth.Ch25Curvature
