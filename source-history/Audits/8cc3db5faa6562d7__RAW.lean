import CannasHarness.Chapter02ActualCotangentExactFiberTranslationCanonical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch02ActualExactFiberTranslation
open CannasHarness.Smooth.Ch18ActualCotangentLift
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IP" => 𝓘(ℝ,Phase E)

theorem raw_original_fiber_translation_intrinsic_alpha_plus_d_of_base
    (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) (z : CR) (v : TangentSpace IC z) :
    let T : CR → CR := nativeExactFiberTranslate 1 f
    let w := mfderiv IC IC T z v
    let a : ℝ := z.snd (mfderiv IC IE (fun u : CR => u.proj) z v)
    let b : ℝ := mfderiv IE IR f z.proj (mfderiv IC IE (fun u : CR => u.proj) z v)
    @Eq ℝ ((T z).snd (mfderiv IC IE (fun u : CR => u.proj) (T z) w)) (a + b) := by
  have h := nativeExactFiberTranslate_alpha_shift 1 f hf z
  rw [one_smul] at h
  exact congrArg (fun L : Phase E →L[ℝ] ℝ => L v) h

theorem raw_original_fiber_translation_true_signed_chart_tensor
    (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (u v : TangentSpace IC z) :
    let T : CR → CR := nativeExactFiberTranslate 1 f
    let J := mfderiv IC IC T z
    let D0 := mfderiv IC IP (cotExtChart a) z
    let D1 := mfderiv IC IP (cotExtChart a) (T z)
    (D1 (J v)).2 (D1 (J u)).1 - (D1 (J u)).2 (D1 (J v)).1 =
      (D0 v).2 (D0 u).1 - (D0 u).2 (D0 v).1 :=
  nativeExactFiberTranslate_preserves_canonical_in_chart 1 f hf a z hz u v

local notation "TR" => NativeCot (E := ℝ) (M := ℝ)
local notation "IRCot" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,Fiber ℝ)

theorem raw_original_lift_misses_true_quadratic_fiber_diffeomorphism :
    ∃ F : TR ≃ₘ⟮IRCot,IRCot⟯ TR,
      (∀ z : TR, (F z).proj = z.proj ∧ (F z).snd (1 : ℝ) =
        z.snd (1 : ℝ) + (z.proj + z.proj)) ∧
      ∀ g : ℝ ≃ₘ⟮IR,IR⟯ ℝ, (fun z : TR => F z) ≠
        fun z : TR => (⟨g z.proj, z.snd.comp (mfderiv IR IR g.symm (g z.proj))⟩ : TR) := by
  refine ⟨nativeExactFiberTranslateDiffeomorph 1 quadraticFiberPotential
    quadraticFiberPotential_smooth, ?_, ?_⟩
  · intro z
    exact ⟨rfl,nativeQuadraticFiberTranslate_concrete_shift z⟩
  · intro g
    exact nativeQuadraticFiberTranslate_not_lift g

#print axioms raw_original_fiber_translation_intrinsic_alpha_plus_d_of_base
#print axioms raw_original_fiber_translation_true_signed_chart_tensor
#print axioms raw_original_lift_misses_true_quadratic_fiber_diffeomorphism
