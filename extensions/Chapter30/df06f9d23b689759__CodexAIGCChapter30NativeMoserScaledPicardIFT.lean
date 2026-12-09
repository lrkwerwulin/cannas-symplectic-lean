import CannasHarness.CodexAIGCChapter30NativeMoserSmoothOperator
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth normalized Picard solutions on a fixed unit interval.
The elapsed physical time is a scalar parameter, so the path-variable
derivative at zero elapsed time is the actual identity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section
open scoped ContDiff Topology Interval
open Set Filter MeasureTheory ContinuousLinearMap

namespace CannasHarness.Smooth.Ch30NativeMoser

section IFT

variable {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C]

private def nativePicardShear {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] C) : (P × C) ≃L[ℝ] (P × C) where
  toFun v := (v.1,v.2-L v.1)
  invFun v := (v.1,v.2+L v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · rfl
    · change x.2+y.2-L (x.1+y.1) = (x.2-L x.1)+(y.2-L y.1)
      rw [L.map_add]
      abel
  map_smul' a v := by simp [smul_sub]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (L.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (L.continuous.comp continuous_fst))

private theorem nativePicardShear_toCLM {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] C) :
    (nativePicardShear L : (P×C) →L[ℝ] (P×C)) =
      (fst ℝ P C).prod (snd ℝ P C - L.comp (fst ℝ P C)) := by
  ext v <;> rfl

private def nativeScaledEquation (j : E →L[ℝ] C) (Q : C → C)
    (v : (E × ℝ) × C) : (E × ℝ) × C :=
  (v.1,v.2-(j v.1.1+v.1.2 • Q v.2))

private theorem nativeScaledEquation_smooth (j : E →L[ℝ] C) (Q : C → C)
    (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (nativeScaledEquation j Q) := by
  unfold nativeScaledEquation
  have hF : ContDiff ℝ ∞ (@Prod.fst (E × ℝ) C) := contDiff_fst
  have hS : ContDiff ℝ ∞ (@Prod.snd (E × ℝ) C) := contDiff_snd
  exact hF.prodMk (hS.sub ((j.contDiff.comp (contDiff_fst.comp hF)).add
    ((contDiff_snd.comp hF).smul (hQ.comp hS))))

private theorem nativeScaledEquation_deriv (j : E →L[ℝ] C) (Q : C → C)
    (hQ : Differentiable ℝ Q) (x₀ : E) :
    HasFDerivAt (nativeScaledEquation j Q)
      (nativePicardShear ((j.comp (fst ℝ E ℝ)) + (snd ℝ E ℝ).smulRight (Q (j x₀))) :
        ((E × ℝ) × C) →L[ℝ] ((E × ℝ) × C)) ((x₀,0),j x₀) := by
  let P := E × ℝ
  let z₀ : P × C := ((x₀,0),j x₀)
  let Lp : (P×C) →L[ℝ] P := fst ℝ P C
  let Lc : (P×C) →L[ℝ] C := snd ℝ P C
  let Lj : P →L[ℝ] C := j.comp (fst ℝ E ℝ)
  let Ls : P →L[ℝ] ℝ := snd ℝ E ℝ
  let D : C →L[ℝ] C := fderiv ℝ Q (j x₀)
  have hp : HasFDerivAt (@Prod.fst P C) Lp z₀ := Lp.hasFDerivAt
  have hc : HasFDerivAt (@Prod.snd P C) Lc z₀ := Lc.hasFDerivAt
  have hj : HasFDerivAt (fun z : P×C => j z.1.1) (Lj.comp Lp) z₀ :=
    Lj.hasFDerivAt.comp z₀ hp
  have hs : HasFDerivAt (fun z : P×C => z.1.2) (Ls.comp Lp) z₀ :=
    Ls.hasFDerivAt.comp z₀ hp
  have hq : HasFDerivAt (fun z : P×C => Q z.2) (D.comp Lc) z₀ :=
    ((hQ (j x₀)).hasFDerivAt).comp z₀ hc
  have hsq : HasFDerivAt (fun z : P×C => z.1.2 • Q z.2)
      (((Ls.comp Lp).smulRight (Q (j x₀)))) z₀ := by
    have ht := hs.smul hq
    have hfun : ((fun z : P×C => z.1.2) • (fun z : P×C => Q z.2)) =
        (fun z : P×C => z.1.2 • Q z.2) := rfl
    rw [hfun] at ht
    simpa only [z₀,zero_smul,zero_add] using ht
  have hd := hp.prodMk (hc.sub (hj.add hsq))
  have he : (nativePicardShear (Lj+Ls.smulRight (Q (j x₀))) : (P×C) →L[ℝ] (P×C)) =
      Lp.prod (Lc-(Lj.comp Lp+(Ls.comp Lp).smulRight (Q (j x₀)))) := by
    rw [nativePicardShear_toCLM]
    rfl
  rw [show (nativePicardShear (j.comp (fst ℝ E ℝ)+(snd ℝ E ℝ).smulRight (Q (j x₀))) :
      (P×C) →L[ℝ] (P×C)) =
       Lp.prod (Lc-(Lj.comp Lp+(Ls.comp Lp).smulRight (Q (j x₀)))) from he]
  exact hd

variable [CompleteSpace E] [CompleteSpace C]

/-- A true local smooth branch for the scaled path equation. Its
last clause gives uniqueness against any sufficiently nearby
parameter and path solving that same equation. No contraction
or pre-existing parameter smoothness is assumed. -/
theorem nativeScaledPicardIFT (j : E →L[ℝ] C) (Q : C → C)
    (hQ : ContDiff ℝ ∞ Q) (x₀ : E) :
    ∃ ψ : E × ℝ → C,
      ContDiffAt ℝ ∞ ψ (x₀,0) ∧ ψ (x₀,0) = j x₀ ∧
      (∀ᶠ p in 𝓝 (x₀,(0:ℝ)), ψ p = j p.1 + p.2 • Q (ψ p)) ∧
      ∀ᶠ z in 𝓝 ((x₀,(0:ℝ)),j x₀),
        z.2 = j z.1.1 + z.1.2 • Q z.2 → ψ z.1 = z.2 := by
  let H := nativeScaledEquation j Q
  let z₀ := ((x₀,(0:ℝ)),j x₀)
  have hH : ContDiffAt ℝ ∞ H z₀ := (nativeScaledEquation_smooth j Q hQ).contDiffAt
  have hd := nativeScaledEquation_deriv j Q (hQ.differentiable (by simp)) x₀
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let I := hH.toOpenPartialHomeomorph H hd hn
  let R : E × ℝ → (E × ℝ) × C := fun p => (p,0)
  let ψ : E × ℝ → C := fun p => (I.symm (R p)).2
  have hR : ContDiff ℝ ∞ R := contDiff_id.prodMk contDiff_const
  have hH0 : H z₀ = R (x₀,0) := by simp [H,z₀,R,nativeScaledEquation]
  have hs : z₀ ∈ I.source := hH.mem_toOpenPartialHomeomorph_source hd hn
  have ht : R (x₀,0) ∈ I.target := by
    rw [← hH0]
    exact hH.image_mem_toOpenPartialHomeomorph_target hd hn
  have hI : (I : ((E × ℝ) × C) → (E × ℝ) × C) = H := rfl
  have hInv : ContDiffAt ℝ ∞ I.symm (R (x₀,0)) := by
    rw [← hH0]
    exact hH.to_localInverse hd hn
  have hψ : ContDiffAt ℝ ∞ ψ (x₀,0) :=
    contDiffAt_snd.comp (x₀,0) (hInv.comp (x₀,0) hR.contDiffAt)
  have hL := I.left_inv hs
  rw [show I z₀ = R (x₀,0) from hH0] at hL
  have hψ₀ : ψ (x₀,0) = j x₀ := congrArg Prod.snd hL
  refine ⟨ψ,hψ,hψ₀,?_,?_⟩
  · filter_upwards [hR.continuous.continuousAt (I.open_target.mem_nhds ht)] with p hp
    have he : H (I.symm (R p)) = R p := I.right_inv hp
    have hfirst : (I.symm (R p)).1 = p := congrArg Prod.fst he
    have hsecond : ψ p - (j (I.symm (R p)).1.1 + (I.symm (R p)).1.2 • Q (ψ p)) = 0 :=
      congrArg Prod.snd he
    rw [hfirst] at hsecond
    exact sub_eq_zero.mp hsecond
  · filter_upwards [I.open_source.mem_nhds hs] with z hz he
    have heq : I z = R z.1 := by
      rw [hI]
      change (z.1,z.2 - (j z.1.1+z.1.2 • Q z.2)) = (z.1,0)
      exact Prod.ext rfl (sub_eq_zero.mpr he)
    have hin := I.left_inv hz
    rw [heq] at hin
    exact congrArg Prod.snd hin

end IFT

section Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Actual parameter domain for normalized Picard paths. -/
abbrev NativePicardUnit := Set.Icc (0:ℝ) 1

local notation "T" => NativePicardUnit

local instance : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc

/-- Continuous retraction of the real line to the unit interval. -/
def nativePicardUnitClamp (t : ℝ) : T :=
  ⟨max 0 (min 1 t),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem nativePicardUnitClamp_continuous : Continuous nativePicardUnitClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

@[simp] theorem nativePicardUnitClamp_val (t : T) : nativePicardUnitClamp t.val = t := by
  apply Subtype.ext
  change max 0 (min 1 t.val) = t.val
  rw [min_eq_right t.property.2,max_eq_right t.property.1]

private def nativePicardPrimitive (w : C(T,E)) : C(T,E) where
  toFun t := ∫ τ in (0:ℝ)..t.val, w (nativePicardUnitClamp τ)
  continuous_toFun := by
    have hw : Continuous (fun τ => w (nativePicardUnitClamp τ)) :=
      w.continuous.comp nativePicardUnitClamp_continuous
    have hi : Continuous (fun t : ℝ => ∫ τ in (0:ℝ)..t, w (nativePicardUnitClamp τ)) :=
      continuous_iff_continuousAt.mpr (fun t => (hw.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
    exact hi.comp continuous_subtype_val

/-- Genuine bounded Volterra operator on the unit interval. It
integrates from zero to the given path coordinate, not over a varying
path space. The bound is its actual uniform norm estimate. -/
def nativePicardVolterra : C(T,E) →L[ℝ] C(T,E) := by
  let L : C(T,E) →ₗ[ℝ] C(T,E) :=
    { toFun := nativePicardPrimitive
      map_add' := by
        intro f g; ext t
        change (∫ τ in (0:ℝ)..t.val, f (nativePicardUnitClamp τ)+g (nativePicardUnitClamp τ)) =
          (∫ τ in (0:ℝ)..t.val, f (nativePicardUnitClamp τ)) +
          (∫ τ in (0:ℝ)..t.val, g (nativePicardUnitClamp τ))
        exact intervalIntegral.integral_add
          ((f.continuous.comp nativePicardUnitClamp_continuous).intervalIntegrable _ _)
          ((g.continuous.comp nativePicardUnitClamp_continuous).intervalIntegrable _ _)
      map_smul' := by
        intro c f; ext t
        change (∫ τ in (0:ℝ)..t.val, c • f (nativePicardUnitClamp τ)) =
          c • (∫ τ in (0:ℝ)..t.val, f (nativePicardUnitClamp τ))
        exact intervalIntegral.integral_smul c _ }
  refine LinearMap.mkContinuous (E := C(T,E)) (F := C(T,E)) (σ := RingHom.id ℝ) L 1 ?_
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le (L f) (norm_nonneg f)).2
  intro t
  change ‖∫ τ in (0:ℝ)..t.val, f (nativePicardUnitClamp τ)‖ ≤ ‖f‖
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t.val)
    (f := fun τ => f (nativePicardUnitClamp τ)) (C := ‖f‖)
    (fun τ _ => f.norm_coe_le_norm (nativePicardUnitClamp τ))
  rw [sub_zero,abs_of_nonneg t.property.1] at h
  exact h.trans (by simpa only [mul_one,one_mul] using
    mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg f))

@[simp] theorem nativePicardVolterra_apply (f : C(T,E)) (t : T) :
    nativePicardVolterra f t = ∫ τ in (0:ℝ)..t.val, f (nativePicardUnitClamp τ) := rfl

/-- Normalized IVP paths have a true jointly smooth implicit branch
in both initial value and signed elapsed time. The equation is the
exact Bochner integral equation on the fixed unit interval. -/
theorem nativePicardSmoothBranch [ProperSpace E] (f : C(E,E)) (hf : ContDiff ℝ ∞ f)
    (x₀ : E) :
    ∃ ψ : E × ℝ → C(T,E),
      ContDiffAt ℝ ∞ ψ (x₀,0) ∧ ψ (x₀,0) = ContinuousMap.const T x₀ ∧
      (∀ᶠ p in 𝓝 (x₀,(0:ℝ)), ∀ t : T,
        ψ p t = p.1 + p.2 • (∫ τ in (0:ℝ)..t.val, f (ψ p (nativePicardUnitClamp τ)))) ∧
      ∀ᶠ z in 𝓝 ((x₀,(0:ℝ)),ContinuousMap.const T x₀),
        (∀ t : T, z.2 t = z.1.1 + z.1.2 •
          (∫ τ in (0:ℝ)..t.val, f (z.2 (nativePicardUnitClamp τ)))) → ψ z.1 = z.2 := by
  let j : E →L[ℝ] C(T,E) := ContinuousLinearMap.const ℝ T
  let V : C(T,E) →L[ℝ] C(T,E) := nativePicardVolterra
  let Q : C(T,E) → C(T,E) := V ∘ nativePathSuperposition f
  have hV : ContDiff ℝ ∞ V := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := C(T,E)) (F := C(T,E)) (n := ∞) V
  have hQ : ContDiff ℝ ∞ Q := hV.comp (nativePathSuperposition_contDiff f hf)
  obtain ⟨ψ,hψ,hψ₀,he,hu⟩ := nativeScaledPicardIFT j Q hQ x₀
  refine ⟨ψ,hψ,hψ₀,?_,?_⟩
  · filter_upwards [he] with p hp
    intro t
    exact congrArg (fun w : C(T,E) => w t) hp
  · filter_upwards [hu] with z hz ha
    apply hz
    ext t
    exact ha t

/-- The actual nearby IVP endpoint is jointly smooth in the initial
value and signed elapsed time at zero time. For every sufficiently
near parameter there is a true trajectory of the original autonomous
equation on its entire physical segment, with genuine derivatives
also at its endpoints. This is not a claim of a global smooth flow. -/
theorem nativeSmoothActualPicardEndpoint [ProperSpace E] (f : C(E,E)) (hf : ContDiff ℝ ∞ f)
    (x₀ : E) :
    ∃ Φ : E × ℝ → E, ContDiffAt ℝ ∞ Φ (x₀,0) ∧
      (∀ᶠ x in 𝓝 x₀, Φ (x,0) = x) ∧
      ∀ᶠ p in 𝓝 (x₀,(0:ℝ)), ∃ ζ : ℝ → E, ζ 0 = p.1 ∧ ζ p.2 = Φ p ∧
        ∀ s ∈ Set.uIcc (0:ℝ) p.2, HasDerivAt ζ (f (ζ s)) s := by
  let t₁ : T := ⟨1,by simp⟩
  obtain ⟨ψ,hψ,_,he,_⟩ := nativePicardSmoothBranch f hf x₀
  let Φ : E × ℝ → E := fun p => ψ p t₁
  let e : C(T,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t₁
  have heS : ContDiff ℝ ∞ e := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := C(T,E)) (F := E) (n := ∞) e
  have hΦ : ContDiffAt ℝ ∞ Φ (x₀,0) := heS.contDiffAt.comp (x₀,0) hψ
  refine ⟨Φ,hΦ,?_,?_⟩
  · let j : E → E × ℝ := fun x => (x,0)
    have hj : Continuous j := continuous_id.prodMk continuous_const
    have hh := hj.continuousAt (x := x₀) he
    filter_upwards [hh] with x hx
    simpa only [j,Φ,zero_smul,add_zero] using hx t₁
  · filter_upwards [he] with p hp
    let w : ℝ → E := fun t => f (ψ p (nativePicardUnitClamp t))
    have hw : Continuous w :=
      f.continuous.comp ((ψ p).continuous.comp nativePicardUnitClamp_continuous)
    let γ : ℝ → E := fun t => p.1 + p.2 • (∫ τ in (0:ℝ)..t, w τ)
    have hEq (t : T) : γ t.val = ψ p t := (hp t).symm
    have hγ (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
        HasDerivAt γ (p.2 • f (γ t)) t := by
      have hd := ((hw.integral_hasStrictDerivAt 0 t).hasDerivAt.const_smul p.2).const_add p.1
      have he' : w t = f (γ t) := by
        let r : T := ⟨t,ht⟩
        change f (ψ p (nativePicardUnitClamp r.val)) = f (γ r.val)
        rw [nativePicardUnitClamp_val,hEq r]
      rwa [he'] at hd
    have hγ₀ : γ 0 = p.1 := by simp [γ]
    have hγ₁ : γ 1 = Φ p := hEq t₁
    by_cases hs : p.2 = 0
    · let ζ : ℝ → E := fun t => p.1 + t • f p.1
      have hζ₀ : ζ 0 = p.1 := by simp [ζ]
      have hΦp : Φ p = p.1 := by simpa only [Φ,hs,zero_smul,add_zero] using hp t₁
      refine ⟨ζ,hζ₀,by rw [hs,hζ₀,hΦp],?_⟩
      intro s hs'
      have heq : s = 0 := by simpa [hs] using hs'
      subst s
      rw [hζ₀]
      have hd := ((hasDerivAt_id' (0:ℝ)).smul_const (f p.1)).const_add p.1
      simpa only [one_smul] using hd
    · let ζ : ℝ → E := fun s => γ (s/p.2)
      have hζ₀ : ζ 0 = p.1 := by simp [ζ,hγ₀]
      have hζe : ζ p.2 = Φ p := by simp [ζ,hs,hγ₁]
      refine ⟨ζ,hζ₀,hζe,?_⟩
      intro s ht
      have ht' : s/p.2 ∈ Set.Icc (0:ℝ) 1 := by
        rcases lt_or_gt_of_ne hs with h | h
        · rw [Set.uIcc_of_ge h.le] at ht
          exact ⟨div_nonneg_of_nonpos ht.2 h.le,
            (div_le_iff_of_neg h).2 (by simpa using ht.1)⟩
        · rw [Set.uIcc_of_le h.le] at ht
          exact ⟨div_nonneg ht.1 h.le,(div_le_one h).2 ht.2⟩
      have hd := (hγ (s/p.2) ht').scomp s ((hasDerivAt_id' s).div_const p.2)
      simpa only [Function.comp_def,smul_smul,one_div,inv_mul_cancel₀ hs,one_smul,ζ] using hd

end Volterra
end CannasHarness.Smooth.Ch30NativeMoser
