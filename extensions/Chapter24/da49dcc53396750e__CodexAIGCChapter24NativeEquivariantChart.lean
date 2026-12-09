import CannasHarness.CodexAIGCChapter24NativeStabilizerAverage
import CannasHarness.CodexAIGCChapter24NativeSquareSmoothPatch

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "Iₑ" => 𝓘(ℝ,E)

/-- An actual smooth finite-stabilizer chart, linearized in its true
ambient tangent representation. Both chart domains are open, and the
inverse equivariance is part of the result. -/
structure NativeFiniteEquivariantChart (ψ : SmoothAction D G E M) (p : M) where
  map : OpenPartialHomeomorph M E
  mem_source : p ∈ map.source
  at_center : map p = 0
  derivative : HasMFDerivAt Iₑ Iₑ map p (ContinuousLinearMap.id ℝ E)
  smooth : ContMDiffOn Iₑ Iₑ ∞ map map.source
  smooth_inv : ContMDiffOn Iₑ Iₑ ∞ map.symm map.target
  sourceInvariant : ∀ g : ψ.stabilizer p, MapsTo (ψ.action g.val) map.source map.source
  targetInvariant : ∀ g : ψ.stabilizer p, MapsTo (stabilizerTangent ψ p g) map.target map.target
  equivariant : ∀ (g : ψ.stabilizer p) (x : M), x ∈ map.source →
    map (ψ.action g.val x) = stabilizerTangent ψ p g (map x)
  equivariant_inv : ∀ (g : ψ.stabilizer p) (v : E), v ∈ map.target →
    map.symm (stabilizerTangent ψ p g v) = ψ.action g.val (map.symm v)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem exists_nativeAveragePartialHomeomorph (ψ : SmoothAction D G E M) (p : M)
    [Fintype ↥(ψ.stabilizer p)] :
    ∃ e : OpenPartialHomeomorph M E,
      p ∈ e.source ∧ EqOn e (nativeStabilizerAverage ψ p) e.source ∧
      ContMDiffOn Iₑ Iₑ ∞ e e.source ∧ ContMDiffOn Iₑ Iₑ ∞ e.symm e.target := by
  let c := chartAt E p
  let q := c p
  let A := nativeStabilizerAverage ψ p
  let U := nativeStabilizerChartDomain ψ p
  let W := c.target ∩ c.symm ⁻¹' U
  have hU : IsOpen U := nativeStabilizerChartDomain_open ψ p
  have hpU : p ∈ U := nativeStabilizerChartDomain_contains ψ p
  have hpC : p ∈ c.source := mem_chart_source E p
  have hqC : q ∈ c.target := c.map_source hpC
  have hpq : c.symm q = p := c.left_inv hpC
  have hq : q ∈ W := ⟨hqC,by change c.symm q ∈ U; rw [hpq]; exact hpU⟩
  have hW : IsOpen W := c.isOpen_inter_preimage_symm hU
  have hc : ContMDiffOn Iₑ Iₑ ∞ c c.source := contMDiffOn_chart (I := Iₑ)
  have hcS : ContMDiffOn Iₑ Iₑ ∞ c.symm c.target := contMDiffOn_chart_symm (I := Iₑ)
  let k := A ∘ c.symm
  have hk : ContDiffOn ℝ ∞ k W := ((nativeStabilizerAverage_smooth ψ p).comp
    (hcS.mono inter_subset_left) inter_subset_right).contDiffOn
  have hR : range Iₑ = univ := by rw [modelWithCornersSelf_coe,range_id]
  have hCs : (mfderiv Iₑ Iₑ c.symm q : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    have he := mfderivWithin_range_extChartAt_symm (I := Iₑ) (x := p)
    change mfderivWithin Iₑ Iₑ c.symm (range Iₑ) q = ContinuousLinearMap.id ℝ E at he
    rwa [hR,mfderivWithin_univ] at he
  have hC := (hcS q hqC).contMDiffAt (c.open_target.mem_nhds hqC)
  have hA : MDifferentiableAt Iₑ Iₑ A (c.symm q) := by
    rw [hpq]
    exact (nativeStabilizerAverage_derivative ψ p).mdifferentiableAt
  have hK := mfderiv_comp q hA (hC.mdifferentiableAt (by simp))
  change (mfderiv Iₑ Iₑ k q : E →L[ℝ] E) =
    (mfderiv Iₑ Iₑ A (c.symm q) : E →L[ℝ] E).comp (mfderiv Iₑ Iₑ c.symm q) at hK
  rw [mfderiv_eq_fderiv,hpq,hCs,(nativeStabilizerAverage_derivative ψ p).mfderiv] at hK
  have hK' : fderiv ℝ k q = ContinuousLinearMap.id ℝ E := hK.trans
    (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hD : HasFDerivAt k ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) q := by
    change HasFDerivAt k (ContinuousLinearMap.id ℝ E) q
    rw [← hK']
    exact ((hk q hq).contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp) |>.hasFDerivAt
  obtain ⟨d,hd,_,he,hds,hdi⟩ := squareSmoothPatch_of_equiv_derivative k
    (ContinuousLinearEquiv.refl ℝ E) q W hW hq hk hD
  let e := c.trans d
  refine ⟨e,⟨hpC,hd⟩,?_,?_,?_⟩
  · intro x hx
    change d (c x) = A x
    rw [he]
    change A (c.symm (c x)) = A x
    rw [c.left_inv hx.1]
  · exact hds.contMDiffOn.comp (hc.mono inter_subset_left) inter_subset_right
  · exact hcS.comp (hdi.contMDiffOn.mono inter_subset_left) inter_subset_right

/-- Finite averaging followed by the true IFT and a simultaneous open
stabilizer shrink installs an actual equivariant chart at the fixed point. -/
theorem exists_nativeFiniteEquivariantChart (ψ : SmoothAction D G E M) (p : M)
    [Fintype ↥(ψ.stabilizer p)] :
    ∃ e : NativeFiniteEquivariantChart ψ p, EqOn e.map (nativeStabilizerAverage ψ p) e.map.source := by
  obtain ⟨c,hp,hEq,hC,hCi⟩ := exists_nativeAveragePartialHomeomorph ψ p
  let V : Set M := {x | ∀ g : ψ.stabilizer p, ψ.action g.val x ∈ c.source}
  have hV : IsOpen V := by
    have he : V = ⋂ g : ψ.stabilizer p, (ψ.action g.val) ⁻¹' c.source := by
      ext x
      simp [V]
    rw [he]
    exact isOpen_iInter_of_finite fun g ↦ c.open_source.preimage
      (fixedElement_contMDiff ψ g.val).continuous
  have hpV : p ∈ V := by
    intro g
    rw [show ψ.action g.val p = p from g.property]
    exact hp
  have hsub : V ⊆ c.source := by
    intro x hx
    have h := hx 1
    change ψ.action 1 x ∈ c.source at h
    rwa [ψ.one] at h
  let e := c.restrOpen V hV
  have hs : e.source = V := inter_eq_right.mpr hsub
  have hpc : p ∈ e.source := ⟨hp,hpV⟩
  have heq : EqOn e (nativeStabilizerAverage ψ p) e.source := fun x hx ↦ hEq hx.1
  have hb : e p = 0 := (heq hpc).trans (nativeStabilizerAverage_base ψ p)
  have hEvt : ∀ᶠ x in 𝓝 p, x ∈ e.source := e.open_source.mem_nhds hpc
  have hd : HasMFDerivAt Iₑ Iₑ e p (ContinuousLinearMap.id ℝ E) :=
    (nativeStabilizerAverage_derivative ψ p).congr_of_eventuallyEq (hEvt.mono fun _ hx ↦ heq hx)
  have hS (g : ψ.stabilizer p) : MapsTo (ψ.action g.val) e.source e.source := by
    rw [hs]
    intro x hx h
    rw [← ψ.mul]
    exact hx (h*g)
  have hE (g : ψ.stabilizer p) (x : M) (hx : x ∈ e.source) :
      e (ψ.action g.val x) = stabilizerTangent ψ p g (e x) := by
    rw [heq (hS g hx),heq hx,nativeStabilizerAverage_equivariant]
  have hT (g : ψ.stabilizer p) : MapsTo (stabilizerTangent ψ p g) e.target e.target := by
    intro y hy
    have hx := e.map_target hy
    have h := e.map_source (hS g hx)
    rwa [hE g (e.symm y) hx,e.right_inv hy] at h
  have hInv (g : ψ.stabilizer p) (y : E) (hy : y ∈ e.target) :
      e.symm (stabilizerTangent ψ p g y) = ψ.action g.val (e.symm y) := by
    have hx := e.map_target hy
    have h := hE g (e.symm y) hx
    rw [e.right_inv hy] at h
    rw [← h,e.left_inv (hS g hx)]
  refine ⟨⟨e,hpc,hb,hd,hC.mono inter_subset_left,hCi.mono ?_,hS,hT,hE,hInv⟩,heq⟩
  exact inter_subset_left

end CannasHarness.Smooth.Ch24FiniteSlice
