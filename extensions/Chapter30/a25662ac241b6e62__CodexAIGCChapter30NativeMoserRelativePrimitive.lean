import CannasHarness.CodexAIGCChapter30NativeCouplingMoment
import CannasHarness.CodexAIGCChapter26CylinderEndpointCore
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The genuine relative primitive for the actual open Moser
cylinder of Cannas Lemma 30.6. The homotopy is a smooth radial
retraction inside that same strip, not an ambient extension of
its differential forms. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function MeasureTheory ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.Ch30NativeCouplingMoment
open CannasHarness.Smooth.Ch26InvariantExtension

namespace CannasHarness.Smooth.Ch30NativeMoser

section Pullback
variable {E F G M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace G P]

private theorem relative_pullback_comp {k : ℕ} (g : N → P) (f : M → N)
    (hg : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ g) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (A : Form G P k) :
    Form.pullback (E := E) (g ∘ f) A =
      Form.pullback (E := E) f (Form.pullback (E := F) g A) := by
  funext p
  have h := mfderiv_comp p ((hg (f p)).mdifferentiableAt (by simp))
    ((hf p).mdifferentiableAt (by simp))
  let D : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p
  let L : F →L[ℝ] G := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,G) g (f p)
  have h' : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,G) (g ∘ f) p : E →L[ℝ] G) = L.comp D := h
  apply ContinuousAlternatingMap.ext
  intro v
  change A (g (f p)) (fun i => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,G) (g ∘ f) p : E →L[ℝ] G) (v i)) =
    A (g (f p)) (fun i => L (D (v i)))
  rw [h']
  rfl

private theorem relative_pullback_zero {k : ℕ} (f : M → N) :
    Form.pullback (E := E) f (0 : Form F N k) = 0 := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem relative_pullback_id {k : ℕ} (A : Form E M k) :
    Form.pullback (E := E) (id : M → M) A = A := by
  funext p
  unfold Form.pullback
  rw [mfderiv_id]
  rfl

end Pullback

section Topology

variable {Z : Type*} [TopologicalSpace Z]

/-- The literal symmetric open time strip around the actual zero level. -/
def nativeMoserStrip (ε : ℝ) : TopologicalSpace.Opens (Z × ℝ) :=
  ⟨{p | |p.2| < ε}, isOpen_lt continuous_snd.abs continuous_const⟩

/-- The carrier of the actual open strip, with inherited topology. -/
abbrev NativeMoserStripType (ε : ℝ) := ↥(nativeMoserStrip (Z := Z) ε)

end Topology

section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance relativeCylinderCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance relativeCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ)
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ
local notation "IZ" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,E × ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E × ℝ))

/-- Inclusion of the actual central level into its open strip. -/
def nativeStripZero (hε : 0 < ε) (z : Z) : S :=
  ⟨(z,0),by change |(0 : ℝ)| < ε; simpa only [abs_zero] using hε⟩

/-- Actual globally smooth homotopy time, whose values are in [0,1].
For every time it remains inside the literal strip, including for
negative values of its second coordinate. -/
def nativeStripRadial (q : ℝ × S) : S :=
  ⟨(q.2.val.1,Real.smoothTransition q.1 * q.2.val.2),by
    have h := q.2.property
    change |q.2.val.2| < ε at h
    change |Real.smoothTransition q.1 * q.2.val.2| < ε
    rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt h⟩

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem stripFst_smooth : ContMDiff IC IZ ∞ (fun q : S => q.val.1) := by
  have h : ContMDiff IC IZ ∞ (@Prod.fst Z ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  exact h.comp contMDiff_subtype_val

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem stripSnd_smooth : ContMDiff IC IR ∞ (fun q : S => q.val.2) := by
  have h : ContMDiff IC IR ∞ (@Prod.snd Z ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  exact h.comp contMDiff_subtype_val

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeStripZero_smooth (hε : 0 < ε) :
    ContMDiff IZ IC ∞ (nativeStripZero (Z := Z) ε hε) := by
  apply (ContMDiff.subtypeVal_comp_iff (nativeMoserStrip ε) _).mp
  rw [modelWithCornersSelf_prod]
  exact contMDiff_id.prodMk contMDiff_const

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeStripRadial_smooth : ContMDiff IH IC ∞ (nativeStripRadial (Z := Z) ε) := by
  apply (ContMDiff.subtypeVal_comp_iff (nativeMoserStrip ε) _).mp
  have ht : ContMDiff IH IR ∞ (fun q : ℝ × S => Real.smoothTransition q.1) :=
    (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst
  have hu : ContMDiff IH IZ ∞ (fun q : ℝ × S => q.2.val.1) :=
    (stripFst_smooth (E := E) (Z := Z) ε).comp contMDiff_snd
  have hv : ContMDiff IH IR ∞ (fun q : ℝ × S => q.2.val.2) :=
    (stripSnd_smooth (E := E) (Z := Z) ε).comp contMDiff_snd
  rw [modelWithCornersSelf_prod]
  exact hu.prodMk (ht.mul hv)

theorem nativeStripRadial_one (p : S) : nativeStripRadial ε (1,p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · simp only [nativeStripRadial,Real.smoothTransition.one,one_mul]

theorem nativeStripRadial_zero (hε : 0 < ε) (p : S) :
    nativeStripRadial ε (0,p) = nativeStripZero ε hε p.val.1 := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · simp only [nativeStripRadial,nativeStripZero,Real.smoothTransition.zero,zero_mul]

/-- Actual Bochner primitive from the already verified manifold
cylinder operator, applied to this exact radial homotopy. -/
def nativeStripRelativePrimitive (Δ : Form V S 2) : Form V S 1 :=
  manifoldCylinderPrimitive (E := V) (nativeStripRadial ε) Δ 0 1

variable [FiniteDimensional ℝ E]

theorem nativeStripRelativePrimitive_smooth (Δ : Form V S 2) (hΔ : Δ.IsSmooth) :
    (nativeStripRelativePrimitive ε Δ).IsSmooth :=
  manifoldCylinderPrimitive_smooth (nativeStripRadial ε) (nativeStripRadial_smooth ε) Δ hΔ 0 1

/-- Relative Poincare lemma on the actual open strip, with the
literal zero-section pullback as the only relative hypothesis. -/
theorem nativeStripRelativePrimitive_derivative (hε : 0 < ε)
    (Δ : Form V S 2) (hΔ : Δ.IsSmooth) (hc : Δ.IsClosed)
    (h₀ : Form.pullback (E := E) (nativeStripZero ε hε) Δ = 0) :
    (nativeStripRelativePrimitive ε Δ).exteriorDerivative = Δ := by
  have h := manifoldCylinderPrimitive_endpoint (E := V) (nativeStripRadial ε)
    (nativeStripRadial_smooth ε) Δ hΔ hc 0 1
  have h1 : (fun p : S => nativeStripRadial ε (1,p)) = id :=
    funext (nativeStripRadial_one ε)
  have h0 : (fun p : S => nativeStripRadial ε (0,p)) =
    nativeStripZero ε hε ∘ (fun p : S => p.val.1) :=
    funext (nativeStripRadial_zero ε hε)
  rw [h1,h0,relative_pullback_id,relative_pullback_comp _ _ (nativeStripZero_smooth ε hε)
    (stripFst_smooth ε), h₀, relative_pullback_zero,sub_zero] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem nativeStripRelativePrimitive_eval_integral
    (Δ : Form V S 2) (hΔ : Δ.IsSmooth) (p : S) (u : V) :
    Form.eval₁ (nativeStripRelativePrimitive ε Δ) p u =
      ∫ t in (0:ℝ)..1, Form.eval₂ Δ (nativeStripRadial ε (t,p))
        ((mfderiv IH IC (nativeStripRadial ε) (t,p) : (ℝ × V) →L[ℝ] V) (1,0))
        ((mfderiv IH IC (nativeStripRadial ε) (t,p) : (ℝ × V) →L[ℝ] V) (0,u)) := by
  let A (t : ℝ) : NativeAlt V 1 :=
    manifoldCylinderVertical (E := V) (nativeStripRadial ε) Δ t p
  have hi : IntervalIntegrable A volume 0 1 :=
    (manifoldCylinderVertical_continuous_time (E := V) (nativeStripRadial ε)
      (nativeStripRadial_smooth ε) Δ hΔ p).intervalIntegrable 0 1
  let C := ContinuousAlternatingMap.apply ℝ V ℝ ![u]
  change C (∫ t in (0 : ℝ)..1, A t) = _
  rw [← C.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro t _
  let r := nativeStripRadial ε (t,p)
  let D : (ℝ × V) →L[ℝ] V := mfderiv IH IC (nativeStripRadial ε) (t,p)
  let Q : NativeAlt V 2 := Δ r
  change (((Q.compContinuousLinearMap D).curryLeft ((1,0) : ℝ × V)).compContinuousLinearMap
    (ContinuousLinearMap.inr ℝ ℝ V)) ![u] = Q ![D (1,0),D (0,u)]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,curryLeft_apply_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem nativeStripRadial_timeZero
    (hε : 0 < ε) (z : Z) (r : ℝ) :
    (mfderiv IH IC (nativeStripRadial ε) (r,nativeStripZero ε hε z) :
      (ℝ × V) →L[ℝ] V) (1,0) = 0 := by
  let p := nativeStripZero ε hε z
  let j : ℝ → ℝ × S := fun t => (t,p)
  have hj : ContMDiff IR IH ∞ j := contMDiff_id.prodMk contMDiff_const
  have h0 : (nativeStripRadial ε) ∘ j = fun _ => p := by
    funext t
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change Real.smoothTransition t * (0 : ℝ) = 0
      exact mul_zero _
  have hdj : (mfderiv IR IH j r : ℝ →L[ℝ] (ℝ × V)) = ContinuousLinearMap.inl ℝ ℝ V :=
    mfderiv_prod_left (I := IR) (I' := IC)
  have he₀ := ((nativeStripRadial_smooth (E := E) (Z := Z) ε) (j r)).mdifferentiableAt (by simp)
  have h := mfderiv_comp r he₀ ((hj r).mdifferentiableAt (by simp))
  rw [h0,mfderiv_const,hdj] at h
  have he := DFunLike.congr_fun h (1 : ℝ)
  change (0 : V) = (mfderiv IH IC (nativeStripRadial ε) (r,p) : (ℝ × V) →L[ℝ] V) (1,0) at he
  exact he.symm

omit [FiniteDimensional ℝ E] in
/-- This is pointwise vanishing of the entire one-form at the
zero section, including the normal slot, not just vanishing after pullback. -/
theorem nativeStripRelativePrimitive_value_zero (hε : 0 < ε)
    (Δ : Form V S 2) (hΔ : Δ.IsSmooth) (z : Z) :
    (show NativeAlt V 1 from nativeStripRelativePrimitive ε Δ (nativeStripZero ε hε z)) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (![v 0] : Fin 1 → V) = v := by
    funext i
    fin_cases i
    rfl
  rw [← hv]
  change Form.eval₁ (nativeStripRelativePrimitive ε Δ) (nativeStripZero ε hε z) (v 0) = 0
  rw [nativeStripRelativePrimitive_eval_integral ε Δ hΔ]
  have h0 (t : ℝ) : Form.eval₂ Δ (nativeStripRadial ε (t,nativeStripZero ε hε z))
      ((mfderiv IH IC (nativeStripRadial ε) (t,nativeStripZero ε hε z) : (ℝ × V) →L[ℝ] V) (1,0))
      ((mfderiv IH IC (nativeStripRadial ε) (t,nativeStripZero ε hε z) : (ℝ × V) →L[ℝ] V) (0,v 0)) = 0 := by
    rw [nativeStripRadial_timeZero]
    exact (show NativeAlt V 2 from Δ (nativeStripRadial ε (t,nativeStripZero ε hε z))).map_coord_zero 0 rfl
  simp only [h0,intervalIntegral.integral_zero]

omit [FiniteDimensional ℝ E] in
/-- The original circle on Z acts on the actual open strip, with
the coordinate x unchanged. -/
def nativeMoserStripAction (a : NativeCircleAction E Z) : NativeCircleAction V S where
  act g q := ⟨(a.act g q.val.1,q.val.2),q.property⟩
  unit p := Subtype.ext (Prod.ext (a.unit p.val.1) rfl)
  mul g h p := Subtype.ext (Prod.ext (a.mul g h p.val.1) rfl)
  smooth := by
    apply (ContMDiff.subtypeVal_comp_iff (nativeMoserStrip ε) _).mp
    exact (nativeCouplingCylinderAction a).smooth.comp
      (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeStripRadial_equivariant (a : NativeCircleAction E Z) (g : Circle) (r : ℝ) (p : S) :
    nativeStripRadial ε (r,(nativeMoserStripAction ε a).act g p) =
      (nativeMoserStripAction ε a).act g (nativeStripRadial ε (r,p)) := Subtype.ext rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem nativeStripRadial_generator (a : NativeCircleAction E Z) (r : ℝ) (p : S) :
    (mfderiv IH IC (nativeStripRadial ε) (r,p) : (ℝ × V) →L[ℝ] V)
      (0,(nativeMoserStripAction ε a).generator p) =
      (nativeMoserStripAction ε a).generator (nativeStripRadial ε (r,p)) := by
  let b := nativeMoserStripAction ε a
  let j : ℝ → ℝ × S := fun t => (r,b.orbitCurve p t)
  have hJ : ContMDiff IR IH ∞ j := contMDiff_const.prodMk (b.orbitCurve_smooth p)
  have h0 : j 0 = (r,p) := Prod.ext rfl (b.orbitCurve_zero p)
  have hh : nativeStripRadial ε ∘ j = b.orbitCurve (nativeStripRadial ε (r,p)) :=
    funext fun t => nativeStripRadial_equivariant ε a (Circle.exp t) r p
  have hdj := mfderiv_prodMk
    (mdifferentiableAt_const : MDifferentiableAt IR IR (fun _ : ℝ => r) 0)
    ((b.orbitCurve_smooth p 0).mdifferentiableAt (by simp))
  rw [mfderiv_const] at hdj
  have h := mfderiv_comp_of_eq
    (((nativeStripRadial_smooth (E := E) (Z := Z) ε) (r,p)).mdifferentiableAt (by simp))
    ((hJ 0).mdifferentiableAt (by simp)) h0
  rw [hh,hdj,h0] at h
  have g := DFunLike.congr_fun h (1 : ℝ)
  change b.generator (nativeStripRadial ε (r,p)) =
    (mfderiv IH IC (nativeStripRadial ε) (r,p) : (ℝ × V) →L[ℝ] V) (0,b.generator p) at g
  exact g.symm

omit [FiniteDimensional ℝ E] in
/-- The canonical primitive is horizontal when the input two-form
annihilates the actual orbit generator. This is the vanishing needed
to keep the later Moser vector tangent to the moment levels. -/
theorem nativeStripRelativePrimitive_horizontal (a : NativeCircleAction E Z)
    (Δ : Form V S 2) (hΔ : Δ.IsSmooth) (hH : (nativeMoserStripAction ε a).Horizontal Δ) :
    (nativeMoserStripAction ε a).Horizontal (nativeStripRelativePrimitive ε Δ) := by
  intro p v i hi
  fin_cases i
  have hv : (![v 0] : Fin 1 → V) = v := by
    funext i
    fin_cases i
    rfl
  rw [← hv]
  change Form.eval₁ (nativeStripRelativePrimitive ε Δ) p (v 0) = 0
  rw [show v 0 = (nativeMoserStripAction ε a).generator p from hi,
    nativeStripRelativePrimitive_eval_integral ε Δ hΔ]
  have hw (t : ℝ) : Form.eval₂ Δ (nativeStripRadial ε (t,p))
      ((mfderiv IH IC (nativeStripRadial ε) (t,p) : (ℝ × V) →L[ℝ] V) (1,0))
      ((mfderiv IH IC (nativeStripRadial ε) (t,p) : (ℝ × V) →L[ℝ] V)
        (0,(nativeMoserStripAction ε a).generator p)) = 0 := by
    rw [nativeStripRadial_generator ε a]
    exact hH _ ![_,_] 1 rfl
  simp only [hw,intervalIntegral.integral_zero]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem nativeStripRadial_translateD (a : NativeCircleAction E Z) (g : Circle)
    (r : ℝ) (p : S) (w : ℝ × V) :
    (mfderiv IH IC (nativeStripRadial ε) (r,(nativeMoserStripAction ε a).act g p) :
      (ℝ × V) →L[ℝ] V) (w.1,(nativeMoserStripAction ε a).translateD g p w.2) =
      (nativeMoserStripAction ε a).translateD g (nativeStripRadial ε (r,p))
        ((mfderiv IH IC (nativeStripRadial ε) (r,p) : (ℝ × V) →L[ℝ] V) w) := by
  let b := nativeMoserStripAction ε a
  let F : ℝ × S → ℝ × S := Prod.map id (b.act g)
  let H : ℝ × S → S := nativeStripRadial ε
  let G : S → S := b.act g
  have hF : ContMDiff IH IH ∞ F := contMDiff_fst.prodMk ((b.translate_smooth g).comp contMDiff_snd)
  have hH : ContMDiff IH IC ∞ H := nativeStripRadial_smooth ε
  have hG : ContMDiff IC IC ∞ G := b.translate_smooth g
  have he : H ∘ F = G ∘ H := funext fun q => nativeStripRadial_equivariant ε a g q.1 q.2
  have h₁ := mfderiv_comp (r,p) ((hH (F (r,p))).mdifferentiableAt (by simp))
    ((hF (r,p)).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp (r,p) ((hG (H (r,p))).mdifferentiableAt (by simp))
    ((hH (r,p)).mdifferentiableAt (by simp))
  rw [he] at h₁
  have h := h₁.symm.trans h₂
  have hFD :
      (mfderiv IH IH F (r,p) : (ℝ × V) →L[ℝ] (ℝ × V)) =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (b.translateD g p) := by
    have h' := mfderiv_prodMap (p := (r,p))
      (mdifferentiableAt_id : MDifferentiableAt IR IR (id : ℝ → ℝ) r)
      ((hG p).mdifferentiableAt (by simp))
    rw [mfderiv_id] at h'
    exact h'
  change (mfderiv IH IC H (r,b.act g p) : (ℝ × V) →L[ℝ] V).comp
    (mfderiv IH IH F (r,p)) =
    (b.translateD g (H (r,p))).comp (mfderiv IH IC H (r,p)) at h
  rw [hFD] at h
  exact DFunLike.congr_fun h w

omit [FiniteDimensional ℝ E] in
/-- The canonical relative primitive is equivariant under the literal
circle action, proved by the actual derivatives and Bochner integral. -/
theorem nativeStripRelativePrimitive_invariant (a : NativeCircleAction E Z)
    (Δ : Form V S 2) (hΔ : Δ.IsSmooth) (hI : (nativeMoserStripAction ε a).Invariant Δ) :
    (nativeMoserStripAction ε a).Invariant (nativeStripRelativePrimitive ε Δ) := by
  let b := nativeMoserStripAction ε a
  let η := nativeStripRelativePrimitive ε Δ
  intro g
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let u : V := v 0
  let L := b.translateD g p
  have hV : (![u] : Fin 1 → V) = v := by
    funext i
    fin_cases i
    rfl
  rw [← hV]
  change η (b.act g p) (fun i => L (![u] i)) = η p ![u]
  have hv : (fun i => L (![u] i)) = ![L u] := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  change Form.eval₁ (nativeStripRelativePrimitive ε Δ) (b.act g p) (L u) =
    Form.eval₁ (nativeStripRelativePrimitive ε Δ) p u
  rw [nativeStripRelativePrimitive_eval_integral ε Δ hΔ,
    nativeStripRelativePrimitive_eval_integral ε Δ hΔ]
  apply intervalIntegral.integral_congr
  intro t _
  let W := nativeStripRadial ε (t,p)
  let D : (ℝ × V) →L[ℝ] V := mfderiv IH IC (nativeStripRadial ε) (t,p)
  let T := b.translateD g W
  have hA := nativeStripRadial_translateD ε a g t p ((1,0) : ℝ × V)
  change (mfderiv IH IC (nativeStripRadial ε) (t,b.act g p) : (ℝ × V) →L[ℝ] V)
    (1,L 0) = T (D (1,0)) at hA
  rw [_root_.map_zero] at hA
  have hB := nativeStripRadial_translateD ε a g t p ((0,u) : ℝ × V)
  change (mfderiv IH IC (nativeStripRadial ε) (t,b.act g p) : (ℝ × V) →L[ℝ] V)
    (0,L u) = T (D (0,u)) at hB
  change Form.eval₂ Δ (nativeStripRadial ε (t,b.act g p))
    ((mfderiv IH IC (nativeStripRadial ε) (t,b.act g p) : (ℝ × V) →L[ℝ] V) (1,0))
    ((mfderiv IH IC (nativeStripRadial ε) (t,b.act g p) : (ℝ × V) →L[ℝ] V) (0,L u)) =
      Form.eval₂ Δ W (D (1,0)) (D (0,u))
  rw [hA,hB,nativeStripRadial_equivariant ε a]
  have hP := congrArg (fun A : Form V S 2 => Form.eval₂ A W (D (1,0)) (D (0,u))) (hI g)
  change Δ (b.act g W) (fun i => T (![D (1,0),D (0,u)] i)) =
    Δ W ![D (1,0),D (0,u)] at hP
  have he : (fun i => T (![D (1,0),D (0,u)] i)) = ![T (D (1,0)),T (D (0,u))] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at hP

end Strip

end CannasHarness.Smooth.Ch30NativeMoser
