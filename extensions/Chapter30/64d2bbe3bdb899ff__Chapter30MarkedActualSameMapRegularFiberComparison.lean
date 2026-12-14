import CannasHarness.Chapter30MarkedActualCommonRegularMomentChart

/-! Native level geometry on the actual two chart intersections. The
fiber type is the literal equation on the respective original open;
the exact same comparison, not a replacement homeomorphism, is smooth
in the two actual kernel atlases. The formula works at every nonempty
common local slice, not just the regular chart's center value. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 790000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology

section OneChart
variable {V F K : Type}
  [NormedAddCommGroup V] [NormedAddCommGroup F] [NormedAddCommGroup K]

/-- Retain exactly the original level in the actual open. -/
def markedLiteralMomentLevel (O : Set V) (μ : V → F) (r : F) : Set V :=
  {z | z ∈ O ∧ μ z = r}

def markedNativeMomentSlice (a : OpenPartialHomeomorph V (F × K)) (t : F) : Opens K :=
  ⟨(fun u : K => (t,u)) ⁻¹' a.target,a.open_target.preimage (continuous_const.prodMk continuous_id)⟩

private theorem first_coordinate_of_literal_level
    {a : OpenPartialHomeomorph V (F × K)} {μ : V → F} {c t : F}
    (hμ : ∀ q ∈ a.source, μ q = c+(a q).1)
    (z : markedLiteralMomentLevel a.source μ (c+t)) :
    (a z).1 = t :=
  add_left_cancel ((hμ z z.property.1).symm.trans z.property.2)

/-- The native topology is the literal inherited subtype topology.
The homeomorphism is the kernel coordinate of the actual ambient
submersion chart and inserts its genuine fixed first coordinate. -/
def markedLiteralMomentLevelChart
    (a : OpenPartialHomeomorph V (F × K)) (μ : V → F) (c t : F)
    (hμ : ∀ q ∈ a.source, μ q = c+(a q).1) :
    markedLiteralMomentLevel a.source μ (c+t) ≃ₜ markedNativeMomentSlice a t where
  toFun z := ⟨(a z).2,by
    change (t,(a z).2) ∈ a.target
    have h : (t,(a z).2) = a z := by
      apply Prod.ext
      · exact (first_coordinate_of_literal_level hμ z).symm
      · rfl
    rw [h]
    exact a.map_source z.property.1⟩
  invFun u := ⟨a.symm (t,u),by
    have hu : (t,(u:K)) ∈ a.target := u.property
    refine ⟨a.map_target hu,?_⟩
    rw [hμ (a.symm (t,u)) (a.map_target hu),a.right_inv hu]⟩
  left_inv z := by
    apply Subtype.ext
    change a.symm (t,(a z).2) = (z : V)
    have hz : (t,(a z).2) = a z := by
      apply Prod.ext
      · exact (first_coordinate_of_literal_level hμ z).symm
      · rfl
    rw [hz]
    exact a.left_inv z.property.1
  right_inv u := by
    apply Subtype.ext
    change (a (a.symm (t,u))).2 = (u : K)
    rw [a.right_inv u.property]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp (a.continuousOn.comp_continuous continuous_subtype_val
      (fun z => z.property.1))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact a.continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun u => u.property)

/-- The single chart is an actual open embedding on the native level. -/
theorem marked_literal_moment_level_coordinate_isOpenEmbedding
    (a : OpenPartialHomeomorph V (F × K)) (μ : V → F) (c t : F)
    (hμ : ∀ q ∈ a.source, μ q = c+(a q).1) :
    IsOpenEmbedding (fun z : markedLiteralMomentLevel a.source μ (c+t) => (a z).2) :=
  (markedNativeMomentSlice a t).2.isOpenEmbedding_subtypeVal.comp
    (markedLiteralMomentLevelChart a μ c t hμ).isOpenEmbedding

@[implicit_reducible]
def markedLiteralMomentLevelChartedSpace
    (a : OpenPartialHomeomorph V (F × K)) (μ : V → F) (c t : F)
    (hμ : ∀ q ∈ a.source, μ q = c+(a q).1)
    [Nonempty (markedLiteralMomentLevel a.source μ (c+t))] :
    ChartedSpace K (markedLiteralMomentLevel a.source μ (c+t)) :=
  (marked_literal_moment_level_coordinate_isOpenEmbedding a μ c t hμ).singletonChartedSpace

variable [NormedSpace ℝ V] [NormedSpace ℝ F] [NormedSpace ℝ K]

theorem marked_native_moment_slice_inverse_contDiffOn
    (a : OpenPartialHomeomorph V (F × K)) (t : F)
    (hI : ContDiffOn ℝ ∞ a.symm a.target) :
    ContDiffOn ℝ ∞ (fun u : K => a.symm (t,u)) (markedNativeMomentSlice a t) :=
  hI.comp ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn (fun _ h => h)

theorem marked_literal_native_level_inclusion_smooth
    (a : OpenPartialHomeomorph V (F × K)) (μ : V → F) (c t : F)
    (hμ : ∀ q ∈ a.source, μ q = c+(a q).1)
    [Nonempty (markedLiteralMomentLevel a.source μ (c+t))]
    (hI : ContDiffOn ℝ ∞ a.symm a.target) :
    letI := markedLiteralMomentLevelChartedSpace a μ c t hμ
    ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,V) ∞ (Subtype.val : markedLiteralMomentLevel a.source μ (c+t) → V) := by
  letI := markedLiteralMomentLevelChartedSpace a μ c t hμ
  let C := markedLiteralMomentLevelChart a μ c t hμ
  have hF := contMDiff_isOpenEmbedding (I := 𝓘(ℝ,K)) (n := ∞)
    (marked_literal_moment_level_coordinate_isOpenEmbedding a μ c t hμ)
  have hI' := (marked_native_moment_slice_inverse_contDiffOn a t hI).contMDiffOn.comp_contMDiff
    hF (fun z => (C z).property)
  exact hI'.congr fun z => (congrArg Subtype.val (C.left_inv z)).symm

end OneChart

variable {D E N₀ N₁ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "Dual" => (D →L[ℝ] ℝ)

/-- Two literal level patches for every common nonempty slice, with
their actual kernel charts and actual ambient inclusions. The native
diffeomorphism has exactly the old ambient comparison and its inverse
as maps on these points. No quotient structure is asserted. -/
theorem exists_actual_marked_native_same_map_regular_fiber_diffeomorph
    {e : OpenPartialHomeomorph X Y} {p : X} {μ₀ : X → Dual} {μ₁ : Y → Dual}
    {a : OpenPartialHomeomorph X (Dual × (fderiv ℝ μ₀ p).ker)}
    {b : OpenPartialHomeomorph Y (Dual × (fderiv ℝ μ₀ p).ker)}
    (C : MarkedActualCommonRegularMomentChart e p μ₀ μ₁ a b)
    (t : Dual) (h : Nonempty (markedNativeMomentSlice a t)) :
    let K := (fderiv ℝ μ₀ p).ker
    let L₀ := markedLiteralMomentLevel a.source μ₀ (μ₀ p+t)
    let L₁ := markedLiteralMomentLevel b.source μ₁ (μ₀ p+t)
    ∃ (n₀ : Nonempty L₀) (n₁ : Nonempty L₁),
      letI := n₀
      letI := n₁
      letI := markedLiteralMomentLevelChartedSpace a μ₀ (μ₀ p) t C.sourceMomentCoordinate
      letI := markedLiteralMomentLevelChartedSpace b μ₁ (μ₀ p) t C.targetMomentCoordinate
      IsManifold 𝓘(ℝ,K) ∞ L₀ ∧ IsManifold 𝓘(ℝ,K) ∞ L₁ ∧
      ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,X) ∞ (Subtype.val : L₀ → X) ∧
      ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,Y) ∞ (Subtype.val : L₁ → Y) ∧
      ∃ ψ : Diffeomorph 𝓘(ℝ,K) 𝓘(ℝ,K) L₀ L₁ ∞,
        (∀ z : L₀, ((ψ z : L₁) : Y) = e z) ∧
        (∀ w : L₁, ((ψ.symm w : L₀) : X) = e.symm w) := by
  let K := (fderiv ℝ μ₀ p).ker
  let L₀ := markedLiteralMomentLevel a.source μ₀ (μ₀ p+t)
  let L₁ := markedLiteralMomentLevel b.source μ₁ (μ₀ p+t)
  let F₀ := markedLiteralMomentLevelChart a μ₀ (μ₀ p) t C.sourceMomentCoordinate
  let F₁ := markedLiteralMomentLevelChart b μ₁ (μ₀ p) t C.targetMomentCoordinate
  obtain ⟨k⟩ := h
  have hk' : (t,(k:K)) ∈ b.target := C.sameChartTarget.symm ▸ k.property
  have hn₀ : Nonempty L₀ := ⟨F₀.symm k⟩
  have hn₁ : Nonempty L₁ := ⟨F₁.symm ⟨k,hk'⟩⟩
  letI := hn₀
  letI := hn₁
  letI := markedLiteralMomentLevelChartedSpace a μ₀ (μ₀ p) t C.sourceMomentCoordinate
  letI := markedLiteralMomentLevelChartedSpace b μ₁ (μ₀ p) t C.targetMomentCoordinate
  have hE₀ := marked_literal_moment_level_coordinate_isOpenEmbedding
    a μ₀ (μ₀ p) t C.sourceMomentCoordinate
  have hE₁ := marked_literal_moment_level_coordinate_isOpenEmbedding
    b μ₁ (μ₀ p) t C.targetMomentCoordinate
  have hIn (y : Y) (hy : y ∈ b.source) : e.symm y ∈ a.source := by
    rw [C.actualSourceImage] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [e.left_inv (C.sourceIn hz)]
    exact hz
  have hRev (y : Y) (hy : y ∈ b.source) : a (e.symm y) = b y := by
    have hJ := C.sourceComparisonCoordinate (e.symm y) (hIn y hy)
    rw [e.right_inv (C.targetIn hy)] at hJ
    exact hJ.symm
  let E' : L₀ ≃ L₁ :=
    { toFun := fun z => by
        have hx : e z ∈ b.source := by
          rw [C.actualSourceImage]
          exact mem_image_of_mem e z.property.1
        refine ⟨e z,⟨hx,?_⟩⟩
        rw [C.targetMomentCoordinate _ hx,C.sourceComparisonCoordinate z z.property.1,
          ← C.sourceMomentCoordinate z z.property.1]
        exact z.property.2
      invFun := fun w => by
        have hS := hIn w w.property.1
        refine ⟨e.symm w,⟨hS,?_⟩⟩
        rw [C.sourceMomentCoordinate _ hS,hRev w w.property.1,
          ← C.targetMomentCoordinate w w.property.1]
        exact w.property.2
      left_inv := fun z => Subtype.ext (e.left_inv (C.sourceIn z.property.1))
      right_inv := fun w => Subtype.ext (e.right_inv (C.targetIn w.property.1)) }
  have hCoord : (fun w : L₁ => (b w).2) ∘ E' = fun z : L₀ => (a z).2 := by
    funext z
    exact congrArg Prod.snd (C.sourceComparisonCoordinate z z.property.1)
  have hiCoord : (fun z : L₀ => (a z).2) ∘ E'.symm = fun w : L₁ => (b w).2 := by
    funext w
    exact congrArg Prod.snd (hRev w w.property.1)
  have hF : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ E' := by
    apply ContMDiff.of_comp_isOpenEmbedding hE₁
    rw [hCoord]
    exact contMDiff_isOpenEmbedding hE₀
  have hI : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ E'.symm := by
    apply ContMDiff.of_comp_isOpenEmbedding hE₀
    rw [hiCoord]
    exact contMDiff_isOpenEmbedding hE₁
  let ψ : Diffeomorph 𝓘(ℝ,K) 𝓘(ℝ,K) L₀ L₁ ∞ :=
    { toEquiv := E',contMDiff_toFun := hF,contMDiff_invFun := hI }
  exact ⟨hn₀,hn₁,hE₀.isManifold_singleton,hE₁.isManifold_singleton,
    marked_literal_native_level_inclusion_smooth a μ₀ (μ₀ p) t C.sourceMomentCoordinate
      C.sourceChartInverseSmooth,
    marked_literal_native_level_inclusion_smooth b μ₁ (μ₀ p) t C.targetMomentCoordinate
      C.targetChartInverseSmooth,ψ,fun _ => rfl,fun _ => rfl⟩

end Cannas.ActualCoisotropicAffine
