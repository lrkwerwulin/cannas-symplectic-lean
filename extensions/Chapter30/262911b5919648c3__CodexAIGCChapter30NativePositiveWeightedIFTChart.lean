import CannasHarness.CodexAIGCChapter30NativeWeightedModelIntertwiner

/-! A genuine oriented equivariant local coordinate chart at a fixed
point, with the exact weighted Euclidean target of higher excision.
Positivity is that of the actual real transition Jacobian throughout
the shrunken invariant chart neighborhood. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  {a : NativeCircleAction E M} {p : M} {n : ℕ}

/-- Decode the literal standard block coordinate vectors in the
chosen positive reference frame of the original tangent model. -/
def nativeWeightedReference (b₀ : Basis (Fin n × Fin 2) ℝ E) : Model n ≃L[ℝ] E :=
  ((EuclideanSpace.basisFun (Fin n × Fin 2) ℝ).toBasis.equiv b₀ (Equiv.refl _)).toContinuousLinearEquiv

omit [FiniteDimensional ℝ E] in
theorem nativeWeightedReference_single (b₀ : Basis (Fin n × Fin 2) ℝ E)
    (j : Fin n × Fin 2) :
    nativeWeightedReference b₀ (EuclideanSpace.single j (1 : ℝ)) = b₀ j := by
  rw [← EuclideanSpace.basisFun_apply]
  exact Basis.equiv_apply _ _ _ _

omit [FiniteDimensional ℝ E] in
theorem NativeSignedWeightBasis.coordinateTransition_det_pos
    (B : NativeSignedWeightBasis a p n) (b₀ : Basis (Fin n × Fin 2) ℝ E)
    (h : B.basis.toBasis.orientation = b₀.orientation) :
    0 < LinearMap.det ((B.coordinates.trans (nativeWeightedReference b₀)).toLinearEquiv :
      E →ₗ[ℝ] E) := by
  let T := (B.coordinates.trans (nativeWeightedReference b₀)).toLinearEquiv
  have hb : B.basis.toBasis.map T = b₀ := by
    apply DFunLike.ext
    intro j
    change nativeWeightedReference b₀ (B.coordinates (B.basis j)) = b₀ j
    rw [show B.coordinates (B.basis j) = EuclideanSpace.single j (1 : ℝ) from B.basis.repr_self j]
    exact nativeWeightedReference_single b₀ j
  apply (Basis.orientation_comp_linearEquiv_eq_iff_det_pos B.basis.toBasis T).1
  rw [hb,h]

/-- Actual orientation condition on a local weighted chart. Its
Jacobian is taken after the positive reference identification, in the
specific old atlas chart at the fixed point. -/
def nativeWeightedChartTransition (b₀ : Basis (Fin n × Fin 2) ℝ E)
    (p : M) (C : M → Model n) (y : E) : E :=
  nativeWeightedReference b₀ (C ((chartAt E p).symm y))

/-- Actual positive equivariant local chart with the literal
weighted block action, without any closed extension condition. -/
structure NativePositiveWeightedIFTChart (a : NativeCircleAction E M) (p : M)
    (b₀ : Basis (Fin n × Fin 2) ℝ E) where
  chart : OpenPartialHomeomorph M (Model n)
  weights : Fin n → ℤ
  nonzero_weights : ∀ i, weights i ≠ 0
  center_mem : p ∈ chart.source
  center_zero : chart p = 0
  old_source : chart.source ⊆ (chartAt E p).source
  stable_source : ∀ (g : Circle) (x : M), x ∈ chart.source → a.act g x ∈ chart.source
  equivariant : ∀ (g : Circle) (x : M), x ∈ chart.source →
    chart (a.act g x) = blockRotate weights g (chart x)
  smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Model n) ∞ chart chart.source
  smooth_inv : ContMDiffOn 𝓘(ℝ,Model n) 𝓘(ℝ,E) ∞ chart.symm chart.target
  positive_transition : ∀ x ∈ chart.source,
    0 < (fderiv ℝ (nativeWeightedChartTransition b₀ p chart) (chartAt E p x)).det

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- In the original atlas coordinates, the true Haar inverse-function
chart has the identity differential at the center. -/
theorem NativeFixedPointEquivariantChart.writtenAtCenter_hasFDerivAt
    (c : NativeFixedPointEquivariantChart a p) :
    HasFDerivAt (c.chart ∘ (chartAt E p).symm) (ContinuousLinearMap.id ℝ E) (chartAt E p p) := by
  let J := 𝓘(ℝ,E)
  let e := chartAt E p
  let y := e p
  let u : E → M := e.symm
  have hys : y ∈ e.target := e.map_source (mem_chart_source E p)
  have hy : u y = p := e.left_inv (mem_chart_source E p)
  have hu : MDifferentiableAt J J u y :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := J) (n := ∞) p) hys).mdifferentiableAt (by simp)
  have hdu : (mfderiv J J u y : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    have H := mfderivWithin_range_extChartAt_symm (I := J) (x := p)
    simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,Set.range_id,
      mfderivWithin_univ,u,e,y,J] using! H
  have hc : MDifferentiableAt J J c.chart (u y) := by
    rw [hy]
    exact ((c.smooth p c.center_mem).contMDiffAt
      (c.chart.open_source.mem_nhds c.center_mem)).mdifferentiableAt (by simp)
  have H := mfderiv_comp y hc hu
  change (mfderiv J J (c.chart ∘ u) y : E →L[ℝ] E) =
    (show E →L[ℝ] E from mfderiv J J c.chart (u y)).comp
      (show E →L[ℝ] E from mfderiv J J u y) at H
  rw [hy,c.derivative,hdu,ContinuousLinearMap.comp_id,mfderiv_eq_fderiv] at H
  have H' := (mdifferentiableAt_iff_differentiableAt.mp (hc.comp y hu)).hasFDerivAt
  rwa [H] at H'

/-- The actual signed coordinates after an orientation adjustment
and genuine invariant shrink give a positive full local chart. -/
def nativePositiveWeightedIFTChart (hp : p ∈ a.fixedLocus)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ)
    (B : NativeSignedWeightBasis a p n) (b₀ : Basis (Fin n × Fin 2) ℝ E)
    (hB : B.basis.toBasis.orientation = b₀.orientation) :
    NativePositiveWeightedIFTChart a p b₀ := by
  let J := 𝓘(ℝ,E)
  let K := 𝓘(ℝ,Model n)
  let e := chartAt E p
  let c := nativeFixedPointEquivariantChart a hp
  let L := B.coordinates
  let Q := c.chart.trans L.toHomeomorph.toOpenPartialHomeomorph
  let T := B.coordinates.trans (nativeWeightedReference b₀)
  let F := nativeWeightedChartTransition b₀ p Q
  have hQsource : Q.source = c.chart.source := by
    rw [OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source]
    exact inter_univ _
  let S : Set E := e.target ∩ e.symm ⁻¹' c.chart.source
  have hS : IsOpen S := e.continuousOn_symm.isOpen_inter_preimage e.open_target c.chart.open_source
  have h0 : e p ∈ S := by
    refine ⟨e.map_source (mem_chart_source E p),?_⟩
    change e.symm (e p) ∈ c.chart.source
    rw [e.left_inv (mem_chart_source E p)]
    exact c.center_mem
  have hs : ContDiffOn ℝ ∞ F S := by
    apply contMDiffOn_iff_contDiffOn.mp
    change ContMDiffOn J J ∞ (T ∘ c.chart ∘ e.symm) S
    exact T.contDiff.contMDiff.comp_contMDiffOn
      (c.smooth.comp ((contMDiffOn_chart_symm (I := J) (x := p)).mono inter_subset_left)
        inter_subset_right)
  have hf0 : HasFDerivAt F (T : E →L[ℝ] E) (e p) := by
    have H := (T : E →L[ℝ] E).hasFDerivAt.comp (e p) c.writtenAtCenter_hasFDerivAt
    change HasFDerivAt F ((T : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E)) (e p) at H
    rwa [ContinuousLinearMap.comp_id] at H
  let D : Set E := S ∩ (fun y => (fderiv ℝ F y).det) ⁻¹' Ioi (0 : ℝ)
  have hd : IsOpen D := by
    have h1 : ContinuousOn (fderiv ℝ F) S := (hs.fderiv_of_isOpen hS (m := 0) (by simp)).continuousOn
    have h2 : ContinuousOn (fun y => (fderiv ℝ F y).det) S :=
      (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).comp_continuousOn h1
    exact h2.isOpen_inter_preimage hS isOpen_Ioi
  have hD0 : e p ∈ D := by
    refine ⟨h0,?_⟩
    change 0 < (fderiv ℝ F (e p)).det
    rw [hf0.fderiv]
    exact B.coordinateTransition_det_pos b₀ hB
  let W : TopologicalSpace.Opens M :=
    ⟨e.source ∩ e ⁻¹' D,e.continuousOn.isOpen_inter_preimage e.open_source hd⟩
  have hW : p ∈ W := ⟨mem_chart_source E p,hD0⟩
  let U := circleInvariantCore a W
  let C := Q.restrOpen (U : Set M) U.isOpen
  have hCW {x : M} (hx : x ∈ U) : x ∈ e.source ∧ e x ∈ D :=
    circleInvariantCore_subset a W hx
  have hCU {x : M} (hx : x ∈ U) : x ∈ c.chart.source := by
    have H := (hCW hx).2.1.2
    change e.symm (e x) ∈ c.chart.source at H
    rwa [e.left_inv (hCW hx).1] at H
  have hsource (x : M) : x ∈ C.source ↔ x ∈ U := by
    change x ∈ Q.source ∩ (U : Set M) ↔ _
    rw [hQsource]
    exact ⟨fun h => h.2,fun h => ⟨hCU h,h⟩⟩
  have hcenter : p ∈ C.source := (hsource p).2 (circleInvariantCore_contains_fixed a W hp hW)
  have hzero : C p = 0 := by
    change L (c.chart p) = 0
    rw [c.center_zero,map_zero]
  have hstable (g : Circle) (x : M) (hx : x ∈ C.source) : a.act g x ∈ C.source :=
    (hsource _).2 (circleInvariantCore_stable a W g x ((hsource x).1 hx))
  have heq (g : Circle) (x : M) (hx : x ∈ C.source) :
      C (a.act g x) = blockRotate B.weights g (C x) := by
    change L (c.chart (a.act g x)) = blockRotate B.weights g (L (c.chart x))
    rw [c.equivariant g x (hCU ((hsource x).1 hx))]
    exact B.coordinates_equivariant hp hmetric g _
  have hforward : ContMDiffOn J K ∞ C C.source := by
    change ContMDiffOn J K ∞ (L ∘ c.chart) C.source
    exact L.contDiff.contMDiff.comp_contMDiffOn (c.smooth.mono (fun y hy => hCU ((hsource y).1 hy)))
  have hback : ContMDiffOn K J ∞ C.symm C.target := by
    change ContMDiffOn K J ∞ (c.chart.symm ∘ L.symm) C.target
    apply c.smooth_inv.comp L.symm.contDiff.contMDiff.contMDiffOn
    intro y hy
    let x := C.symm y
    have hx : x ∈ C.source := C.map_target hy
    have hxy : L (c.chart x) = y := C.right_inv hy
    change L.symm y ∈ c.chart.target
    rw [← hxy,L.symm_apply_apply]
    exact c.chart.map_source (hCU ((hsource x).1 hx))
  refine ⟨C,B.weights,B.nonzero,hcenter,hzero,
    fun x hx => (hCW ((hsource x).1 hx)).1,hstable,heq,hforward,hback,?_⟩
  intro x hx
  exact (hCW ((hsource x).1 hx)).2.2

theorem exists_nativePositiveWeightedIFTChart
    (hp : p ∈ a.fixedLocus)
    (hi : ∀ᶠ x in 𝓝 p, x ∈ a.fixedLocus → x = p)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ)
    (j : Fin n) (b₀ : Basis (Fin n × Fin 2) ℝ E) :
    Nonempty (NativePositiveWeightedIFTChart a p b₀) := by
  obtain ⟨B,h⟩ := exists_orientedNativeSignedWeightBasis hp hi hmetric j b₀
  exact ⟨nativePositiveWeightedIFTChart hp hmetric B b₀ h⟩

end CannasHarness.Smooth.NativeCartanExcision
