import CannasHarness.CodexAIGCChapter24NativeVariableOrbitDerivative

/-! Actual basicness of the ambient symplectic form restricted to the
literal level: an arbitrary smooth parameter-dependent orbit movement
leaves every local pullback of the restricted two-form unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}

local notation "Iᴅ" => 𝓘(ℝ,D)
local notation "Iₑ" => 𝓘(ℝ,E)
local notation "F" => (D →L[ℝ] ℝ)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeForm_pullback_eval₂
    {N : Type*} [TopologicalSpace N] [ChartedSpace A N]
    (f : N → M) (α : Form E M 2) (a : N) (u v : A) :
    Form.eval₂ (Form.pullback (E := A) f α) a u v =
      Form.eval₂ α (f a) (mfderiv 𝓘(ℝ,A) Iₑ f a u) (mfderiv 𝓘(ℝ,A) Iₑ f a v) := by
  let L : A →L[ℝ] E := mfderiv 𝓘(ℝ,A) Iₑ f a
  change (α (f a)) (L ∘ ![u,v]) = (α (f a)) ![L u,L v]
  congr 1
  funext j
  fin_cases j <;> rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeForm_pullback_comp_at
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g : A → B) (f : B → M) (α : Form E M 2) (a : A)
    (hg : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,B) g a) (hf : MDifferentiableAt 𝓘(ℝ,B) Iₑ f (g a)) :
    Form.pullback (E := A) (f ∘ g) α a = Form.pullback (E := A) g (Form.pullback (E := B) f α) a := by
  have hd := mfderiv_comp a hf hg
  unfold Form.pullback
  rw [hd]
  ext v
  rfl

/-- The field of actual two-form coefficients for a Euclidean-domain
pullback, with the standard tangent-space trivialization. -/
abbrev nativeEuclideanPullback (f : A → M) (α : Form E M 2) :
    A → A [⋀^Fin 2]→L[ℝ] ℝ :=
  Form.pullback (E := A) f α

/-- Actual local basicness: the genuine two-form pullback along the
true orbit-moved map equals the original pullback on the entire open
level parametrization domain. The movement can vary smoothly; no
descended form or quotient smooth structure is a hypothesis. -/
theorem nativeLevel_basic_pullback_variable_move
    (hμ : IsMomentMap ψ η μ) (hα : ψ.IsSymplectic η)
    (ξ : F) (U : Set A) (hU : IsOpen U) (f : A → M) (m : A → G)
    (hf : ContMDiffOn 𝓘(ℝ,A) Iₑ ∞ f U) (hm : ContMDiffOn 𝓘(ℝ,A) Iᴅ ∞ m U)
    (hLevel : ∀ a ∈ U, μ (f a) = ξ) :
    EqOn (nativeEuclideanPullback (fun a ↦ ψ.action (m a) (f a)) η.form)
      (nativeEuclideanPullback f η.form) U := by
  intro a ha
  let b : A → M := fun z ↦ ψ.action (m z) (f z)
  let x := f a
  let g := m a
  let y := b a
  let dF : A →L[ℝ] E := mfderiv 𝓘(ℝ,A) Iₑ f a
  let dB : A →L[ℝ] E := mfderiv 𝓘(ℝ,A) Iₑ b a
  let v : A → E := fun w ↦
    mfderiv Iᴅ Iₑ (fun k : G ↦ ψ.action k x) g (mfderiv 𝓘(ℝ,A) Iᴅ m a w)
  let t : A → E := fun w ↦ mfderiv Iₑ Iₑ (ψ.action g) x (dF w)
  have hv (w : A) : v w ∈ (orbitLinear ψ y).range :=
    nativeOrbit_mfderiv_mem_vertical g x _
  have ht (w : A) : t w ∈ momentKernel (E := E) μ y := by
    change momentLinear (E := E) μ y (mfderiv Iₑ Iₑ (ψ.action g) x (dF w)) = 0
    rw [show y = ψ.action g x from rfl,nativeFixedAction_momentLinear_eq hμ]
    exact momentLinear_mfderiv_eq_zero_of_level hμ f U hU hf ξ hLevel a ha w
  have hd (w : A) : dB w = v w + t w :=
    nativeVariableAction_mfderiv_apply m f a ((hm a ha).contMDiffAt (hU.mem_nhds ha))
      ((hf a ha).contMDiffAt (hU.mem_nhds ha)) w
  have hFixed (u w : A) :
      nativeLevelAmbientBilin η y (t u) (t w) = nativeLevelAmbientBilin η x (dF u) (dF w) := by
    rw [nativeLevelAmbientBilin_eval,nativeLevelAmbientBilin_eval]
    change Form.eval₂ η.form (ψ.action g x) (mfderiv Iₑ Iₑ (ψ.action g) x (dF u))
      (mfderiv Iₑ Iₑ (ψ.action g) x (dF w)) = _
    rw [← nativeForm_pullback_eval₂,hα g]
  have hPair (u w : A) :
      nativeLevelAmbientBilin η y (dB u) (dB w) = nativeLevelAmbientBilin η x (dF u) (dF w) := by
    have hVV := (nativeLevel_pairing_vertical_zero hμ y (hv u)
      (orbitRange_le_momentKernel ψ η μ hμ y (hv w))).1
    have hVT := (nativeLevel_pairing_vertical_zero hμ y (hv u) (ht w)).1
    have hTV := (nativeLevel_pairing_vertical_zero hμ y (hv w) (ht u)).2
    rw [hd u,hd w]
    simpa only [map_add,LinearMap.add_apply,hVV,hVT,hTV,zero_add] using hFixed u w
  have hEval (u w : A) :
      (Form.pullback (E := A) b η.form a) ![u,w] = (Form.pullback (E := A) f η.form a) ![u,w] := by
    change Form.eval₂ (Form.pullback (E := A) b η.form) a u w = Form.eval₂ (Form.pullback (E := A) f η.form) a u w
    rw [nativeForm_pullback_eval₂,nativeForm_pullback_eval₂,
      ← nativeLevelAmbientBilin_eval,← nativeLevelAmbientBilin_eval]
    exact hPair u w
  change Form.pullback (E := A) b η.form a = Form.pullback (E := A) f η.form a
  ext q
  have he : (![q 0,q 1] : Fin 2 → A) = q := by
    funext j
    fin_cases j <;> rfl
  exact he ▸ hEval (q 0) (q 1)

/-- If a second representative map locally equals the actual variable
orbit translate, its true form pullback is equal as well. -/
theorem nativeLevel_basic_pullback_of_eqOn_move
    (hμ : IsMomentMap ψ η μ) (hα : ψ.IsSymplectic η)
    (ξ : F) (U : Set A) (hU : IsOpen U) (f b : A → M) (m : A → G)
    (hf : ContMDiffOn 𝓘(ℝ,A) Iₑ ∞ f U) (hm : ContMDiffOn 𝓘(ℝ,A) Iᴅ ∞ m U)
    (hLevel : ∀ a ∈ U, μ (f a) = ξ)
    (hb : EqOn b (fun a ↦ ψ.action (m a) (f a)) U) :
    EqOn (nativeEuclideanPullback b η.form) (nativeEuclideanPullback f η.form) U := by
  intro a ha
  let t : A → M := fun z ↦ ψ.action (m z) (f z)
  have he : b =ᶠ[𝓝 a] t := by
    filter_upwards [hU.mem_nhds ha] with z hz
    exact hb hz
  calc
    Form.pullback (E := A) b η.form a = Form.pullback (E := A) t η.form a := by
      unfold Form.pullback
      rw [hb ha,he.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := Iₑ)]
    _ = Form.pullback (E := A) f η.form a :=
      nativeLevel_basic_pullback_variable_move hμ hα ξ U hU f m hf hm hLevel ha

end CannasHarness.Smooth.Ch24FiniteSlice
