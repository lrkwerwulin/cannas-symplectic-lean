import CannasHarness.CodexAIGCChapter30NativeCouplingSlice
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The genuine nondegenerate interpolation at the zero level for
Cannas Lemma 30.6. Agreement is imposed only along the level tangent
bundle and on contraction by the actual moment vector, not on the
mixed connection terms. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison
open CannasHarness.Smooth.Ch30NativeCouplingMoment

namespace CannasHarness.Smooth.Ch30NativeMoser

section Fiber

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- True triviality of the left radical of a native alternating tensor. -/
def nondegenerateTensor (A : NativeAlt H 2) : Prop :=
  ∀ u : H, (∀ v : H, A ![u,v] = 0) → u = 0

private def tensorRightRow (A : NativeAlt H 2) (u : H) : H →L[ℝ] ℝ :=
  nativeOneCovector (A.curryLeft u)

private theorem tensorRightRow_apply (A : NativeAlt H 2) (u v : H) :
    tensorRightRow A u v = A ![u,v] := by
  rw [tensorRightRow,nativeOneCovector_apply,curryLeft_apply_apply]

private def tensorLeftRow (A : NativeAlt H 2) (v : H) : H →L[ℝ] ℝ :=
  -tensorRightRow A v

private theorem tensorLeftRow_apply (A : NativeAlt H 2) (v u : H) :
    tensorLeftRow A v u = A ![u,v] := by
  change -(tensorRightRow A v u) = _
  rw [tensorRightRow_apply,alternatingTwo_flip A u v,neg_neg]

end Fiber

section Center

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "V" => E × ℝ

/-- The interpolation has zero left radical at the common moment
level, even when the mixed tangent/time blocks of the endpoints differ.
No restriction on the affine interpolation parameter is needed here. -/
theorem zeroSectionTensor_blend_nondegenerate (A B : NativeAlt V 2) (ξ : E) (s : ℝ)
    (hAn : nondegenerateTensor A)
    (hAB : ∀ u v : E, A ![(u,0),(v,0)] = B ![(u,0),(v,0)])
    (hAX : ∀ v : V, A ![(ξ,0),v] = v.2)
    (hBX : ∀ v : V, B ![(ξ,0),v] = v.2) :
    nondegenerateTensor ((1-s) • A + s • B) := by
  let C : NativeAlt V 2 := (1-s) • A + s • B
  let X : V := (ξ,0)
  let T : V := (0,1)
  change nondegenerateTensor C
  have hCX (v : V) : C ![X,v] = v.2 := by
    change (1-s) * A ![X,v] + s * B ![X,v] = v.2
    rw [hAX,hBX]
    ring
  intro u hu
  have huZ : u.2 = 0 := by
    have he := alternatingTwo_flip C X u
    rw [hu X,hCX] at he
    linarith
  have huE : u = (u.1,0) := Prod.ext rfl huZ
  have hAr (w : E) : A ![u,(w,0)] = 0 := by
    have h := hu (w,0)
    change (1-s) * A ![u,(w,0)] + s * B ![u,(w,0)] = 0 at h
    have he : A ![u,(w,0)] = B ![u,(w,0)] := by
      rw [huE]
      exact hAB u.1 w
    rw [← he] at h
    nlinarith only [h]
  let r : ℝ := A ![u,T]
  have hσu (w : V) : A ![u,w] = w.2 * r := by
    let D := tensorRightRow A u
    have he : (w.1,0) + w.2 • T = w := by
      apply Prod.ext
      · change w.1 + w.2 • (0:E) = w.1
        simp
      · change (0:ℝ) + w.2 * 1 = w.2
        ring
    have hd := D.map_add (w.1,0) (w.2 • T)
    rw [he,_root_.map_smul] at hd
    change D w = D (w.1,0) + w.2 * D T at hd
    change tensorRightRow A u w =
      tensorRightRow A u (w.1,0) + w.2 * tensorRightRow A u T at hd
    rw [tensorRightRow_apply,tensorRightRow_apply,tensorRightRow_apply,hAr,zero_add] at hd
    exact hd
  have hr : u - r • X = 0 := by
    apply hAn
    intro w
    let D := tensorLeftRow A w
    have hl := D.map_sub u (r • X)
    rw [_root_.map_smul] at hl
    change tensorLeftRow A w (u-r • X) =
      tensorLeftRow A w u - r * tensorLeftRow A w X at hl
    rw [tensorLeftRow_apply,tensorLeftRow_apply,tensorLeftRow_apply,hσu,hAX] at hl
    rw [hl]
    ring
  have hux : u = r • X := sub_eq_zero.mp hr
  have hro : r = 0 := by
    have hc := hu T
    rw [hux,← tensorLeftRow_apply,_root_.map_smul,tensorLeftRow_apply,hCX] at hc
    change r * 1 = 0 at hc
    linarith
  rw [hux,hro,zero_smul]

end Center

section Openness

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- The literal affine family of the two actual forms. -/
def nativeAffineTwoForms (A B : Form H M 2) (s : ℝ) : Form H M 2 :=
  (1-s) • A + s • B

theorem nativeAffineTwoForms_smooth (A B : Form H M 2) (hA : A.IsSmooth)
    (hB : B.IsSmooth) (s : ℝ) : (nativeAffineTwoForms A B s).IsSmooth :=
  nativeFormSmooth_add (nativeFormSmooth_smul (1-s) hA) (nativeFormSmooth_smul s hB)

private def tensorBilin (A : NativeAlt H 2) : LinearMap.BilinForm ℝ H :=
  let l := ContinuousLinearMap.coeLM ℝ (M := H) (N₃ := ℝ)
  let C := ofSubsingletonLIE (𝕜 := ℝ) (E := H) (F := ℝ) (0 : Fin 1)
  l.comp (C.symm.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)

private theorem tensorBilin_eval (A : NativeAlt H 2) (u v : H) :
    tensorBilin A u v = A ![u,v] := by
  change tensorRightRow A u v = _
  exact tensorRightRow_apply A u v

variable [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H]

private theorem tensorBilin_nondegenerate (A : NativeAlt H 2) :
    (tensorBilin A).Nondegenerate ↔ nondegenerateTensor A := by
  constructor
  · intro h u hu
    apply h.1 u
    intro v
    rw [tensorBilin_eval]
    exact hu v
  · intro h
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_
    intro u hu
    apply h u
    intro v
    rw [← tensorBilin_eval]
    exact hu v

omit [FiniteDimensional ℝ H] in
private theorem chart_nondegenerate_iff (A : Form H M 2) (p : M) (y : H)
    (hy : y ∈ (chartAt H p).target) :
    nondegenerateTensor (Form.inChart A p y) ↔
    nondegenerateTensor (show NativeAlt H 2 from A ((chartAt H p).symm y)) := by
  let e := (chartAt H p).symm
  let L : H ≃L[ℝ] H := ((mdifferentiable_chart (I := 𝓘(ℝ,H)) p).symm.mfderiv hy)
  have hEval (u v : H) : Form.inChart A p y ![u,v] = A (e y) ![L u,L v] := by
    change A (e y) ((L : H → H) ∘ ![u,v]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · intro h u hu
    obtain ⟨a,rfl⟩ := L.surjective u
    have ha : a = 0 := h a (fun b => (hEval a b).trans (hu (L b)))
    exact ha.symm ▸ L.map_zero
  · intro h u hu
    have hh : L u = 0 := by
      apply h (L u)
      intro v
      obtain ⟨t,rfl⟩ := L.surjective v
      exact (hEval u t).symm.trans (hu t)
    exact L.injective (hh.trans L.map_zero.symm)

/-- Nondegeneracy is jointly open in the interpolation parameter
and in the actual manifold point. The proof is on one genuine
chart near the given point, with no assumed global continuous frame. -/
theorem nativeAffineTwoForms_nondegenerate_isOpen (A B : Form H M 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    IsOpen {sp : ℝ × M | nondegenerateTensor
      (show NativeAlt H 2 from nativeAffineTwoForms A B sp.1 sp.2)} := by
  classical
  let b := Module.finBasis ℝ H
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨s,p⟩ hp
  let e := chartAt H p
  let U := (Set.univ : Set ℝ) ×ˢ e.target
  have hU : IsOpen U := isOpen_univ.prod e.open_target
  let W (q : ℝ × H) : Matrix (Fin (finrank ℝ H)) (Fin (finrank ℝ H)) ℝ :=
    fun i j => (1-q.1) * Form.inChart A p q.2 ![b i,b j] +
      q.1 * Form.inChart B p q.2 ![b i,b j]
  have hW : ContinuousOn W U := by
    intro q hq
    apply continuousWithinAt_pi.mpr
    intro i
    apply continuousWithinAt_pi.mpr
    intro j
    let C := ContinuousAlternatingMap.apply ℝ H ℝ ![b i,b j]
    have ha : ContinuousAt (fun y : H => Form.inChart A p y ![b i,b j]) q.2 :=
      C.continuous.continuousAt.comp ((hA p).continuousOn.continuousAt (e.open_target.mem_nhds hq.2))
    have hb : ContinuousAt (fun y : H => Form.inChart B p y ![b i,b j]) q.2 :=
      C.continuous.continuousAt.comp ((hB p).continuousOn.continuousAt (e.open_target.mem_nhds hq.2))
    have ha' := ha.comp_continuousWithinAt (continuous_snd.continuousWithinAt (s := U) (x := q))
    have hb' := hb.comp_continuousWithinAt (continuous_snd.continuousWithinAt (s := U) (x := q))
    exact ((continuous_const.sub continuous_fst).continuousWithinAt.mul ha').add
      (continuous_fst.continuousWithinAt.mul hb')
  have hdet : ContinuousOn (fun q => (W q).det) U := continuous_id.matrix_det.comp_continuousOn hW
  have hWiff (q : ℝ × H) : (W q).det ≠ 0 ↔
      nondegenerateTensor (Form.inChart (nativeAffineTwoForms A B q.1) p q.2) := by
    let C := Form.inChart (nativeAffineTwoForms A B q.1) p q.2
    have hC : (tensorBilin C).toMatrix b = W q := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply,tensorBilin_eval]
      change Form.inChart (nativeAffineTwoForms A B q.1) p q.2 ![b i,b j] = W q i j
      rw [nativeAffineTwoForms,nativeInChart_add,nativeInChart_smul,nativeInChart_smul]
      rfl
    rw [← hC,← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero,tensorBilin_nondegenerate]
  have hps : p ∈ e.source := mem_chart_source H p
  have hpt : e p ∈ e.target := e.map_source hps
  have h0 : (s,e p) ∈ U := ⟨mem_univ _,hpt⟩
  have hp' : nondegenerateTensor (show NativeAlt H 2 from
      nativeAffineTwoForms A B s (e.symm (e p))) := by
    rw [e.left_inv hps]
    exact hp
  have hd0 := (hWiff (s,e p)).mpr ((chart_nondegenerate_iff _ p (e p) hpt).mpr hp')
  have hnear : ∀ᶠ q in 𝓝 (s,e p), q ∈ U ∧ (W q).det ≠ 0 := by
    have ht := hU.mem_nhds h0
    exact Filter.Eventually.and ht
      ((hdet.continuousAt ht).tendsto
        (isClosed_singleton.isOpen_compl.mem_nhds hd0))
  let f : ℝ × M → ℝ × H := fun q => (q.1,e q.2)
  have he : ContinuousAt e p := e.continuousOn.continuousAt (e.open_source.mem_nhds hps)
  have hf : ContinuousAt f (s,p) :=
    continuous_fst.continuousAt.prodMk (he.comp continuous_snd.continuousAt)
  have hs : ∀ᶠ q : ℝ × M in 𝓝 (s,p), q.2 ∈ e.source :=
    continuous_snd.continuousAt.tendsto (e.open_source.mem_nhds hps)
  filter_upwards [hs,hf.tendsto.eventually hnear] with q hq hq'
  have hqt : e q.2 ∈ e.target := hq'.1.2
  have ht := (chart_nondegenerate_iff (nativeAffineTwoForms A B q.1) p (e q.2) hqt).mp
    ((hWiff (q.1,e q.2)).mp hq'.2)
  rwa [e.left_inv hq] at ht

end Openness

section Geometry

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance moserCylinderCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance moserCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

local notation "V" => E × ℝ
local notation "N" => Z × ℝ
local notation "IZ" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,E × ℝ)

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- Agreement of actual forms pulled back to the real zero section,
and equality of both contractions with dx there, imply that the
actual affine cylinder family is nondegenerate along the center. -/
theorem nativeAffineCylinder_nondegenerate_zero (A B : Form V N 2) (X : Z → E)
    (hA0 : ∀ z : Z, nondegenerateTensor (show NativeAlt V 2 from A (z,0)))
    (hEq : Form.pullback (E := E) (nativeCouplingSlice 0) A =
      Form.pullback (E := E) (nativeCouplingSlice 0) B)
    (hAX : ∀ (z : Z) (v : V), Form.eval₂ A (z,0) (X z,0) v = v.2)
    (hBX : ∀ (z : Z) (v : V), Form.eval₂ B (z,0) (X z,0) v = v.2)
    (s : ℝ) (z : Z) :
    nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s (z,0)) := by
  have hor (u v : E) : A (z,0) ![(u,0),(v,0)] = B (z,0) ![(u,0),(v,0)] := by
    have h := congrArg (fun A : Form E Z 2 => Form.eval₂ A z u v) hEq
    let D : E →L[ℝ] V := mfderiv IZ IC (nativeCouplingSlice (Z := Z) 0) z
    have hD : D = ContinuousLinearMap.inl ℝ E ℝ := nativeCouplingSlice_mfderiv 0 z
    change A (z,0) (fun i => D (![u,v] i)) =
      B (z,0) (fun i => D (![u,v] i)) at h
    have he : (fun i => D (![u,v] i)) = ![(u,0),(v,0)] := by
      rw [hD]
      funext i
      fin_cases i <;> rfl
    rwa [he] at h
  exact zeroSectionTensor_blend_nondegenerate (A (z,0)) (B (z,0)) (X z) s
    (hA0 z) hor (hAX z) (hBX z)

variable [FiniteDimensional ℝ E] [CompactSpace Z]

/-- A single positive time width works simultaneously over every
point of the compact zero level and the entire Moser parameter
interval. This is joint openness plus the actual compact tube lemma. -/
theorem nativeAffineCylinder_uniformStrip (A B : Form V N 2) (hA : A.IsSmooth) (hB : B.IsSmooth)
    (hzero : ∀ (s : ℝ), s ∈ Icc 0 1 → ∀ z : Z,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s (z,0))) :
    ∃ ε > 0, ∀ (s : ℝ), s ∈ Icc 0 1 → ∀ (z : Z) (x : ℝ), |x| < ε →
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s (z,x)) := by
  let K := Icc (0 : ℝ) 1 ×ˢ (univ : Set Z)
  let f : (ℝ × Z) × ℝ → ℝ × N := fun q => (q.1.1,(q.1.2,q.2))
  let O := f ⁻¹' {sp : ℝ × N | nondegenerateTensor
    (show NativeAlt V 2 from nativeAffineTwoForms A B sp.1 sp.2)}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hf : Continuous f := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hO : IsOpen O := (nativeAffineTwoForms_nondegenerate_isOpen A B hA hB).preimage hf
  have h0 : K ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨⟨s,z⟩,x⟩ ⟨hs,hx⟩
    have hxx : x = 0 := hx
    subst x
    exact hzero s hs.1 z
  obtain ⟨U,W,_,hW,hKU,h0W,hUW⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := (0:ℝ))) hO h0
  have hn : (0:ℝ) ∈ W := h0W (mem_singleton 0)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hn)
  refine ⟨ε,hε,?_⟩
  intro s hs z x hx
  have hxs : x ∈ Metric.ball (0 : ℝ) ε := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hx
  have hp : (((s,z),x) : (ℝ × Z) × ℝ) ∈ U ×ˢ W :=
    ⟨hKU ⟨hs,mem_univ z⟩,hball hxs⟩
  exact hUW hp

/-- Genuine central equality of the two pullbacks suffices for a
common strip for the actual affine cylinder forms. -/
theorem nativeAffineCylinder_uniform_of_center (A B : Form V N 2) (X : Z → E)
    (hA : A.IsSmooth) (hB : B.IsSmooth)
    (hA0 : ∀ z : Z, nondegenerateTensor (show NativeAlt V 2 from A (z,0)))
    (hEq : Form.pullback (E := E) (nativeCouplingSlice 0) A =
      Form.pullback (E := E) (nativeCouplingSlice 0) B)
    (hAX : ∀ (z : Z) (v : V), Form.eval₂ A (z,0) (X z,0) v = v.2)
    (hBX : ∀ (z : Z) (v : V), Form.eval₂ B (z,0) (X z,0) v = v.2) :
    ∃ ε > 0, ∀ (s : ℝ), s ∈ Icc 0 1 → ∀ (z : Z) (x : ℝ), |x| < ε →
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s (z,x)) :=
  nativeAffineCylinder_uniformStrip A B hA hB
    (fun s _ z => nativeAffineCylinder_nondegenerate_zero A B X hA0 hEq hAX hBX s z)

end Geometry

section ActualReference

variable {E F Z B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

attribute [local instance] moserCylinderCharts moserCylinderManifold

local notation "V" => E × ℝ
local notation "N" => Z × ℝ
local notation "IZ" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,E × ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {a : NativeCircleAction E Z}

omit [IsManifold 𝓘(ℝ,E) ∞ Z] [IsManifold 𝓘(ℝ,F) ∞ B] in
private theorem principalDerivative_surjective_at (P : NativeCircleProjection (F := F) a B) (z : Z) :
    Surjective (P.projD z) := by
  let b := P.proj z
  have he : P.proj (P.sectionAt b b) = P.proj z := P.section_point b
  obtain ⟨g,hg⟩ := (P.sameFiber (P.sectionAt b b) z).mp he
  intro v
  refine ⟨a.translateD g (P.sectionAt b b) (P.liftD b v),?_⟩
  rw [← hg,P.projD_translate]
  exact P.lift_rightInverse b v

omit [IsManifold 𝓘(ℝ,F) ∞ B] in
/-- The exact native reference cylinder is nondegenerate at the
center whenever the initial reduced tensor is nondegenerate and
the connection is scaled by a nonzero factor. -/
theorem nativeCouplingCylinder_nondegenerate_zero
    (P : NativeCircleProjection (F := F) a B) (Ω : Form F B 2) (hΩ : Ω.IsNondegenerate)
    (θ : NativeCircleConnection a) (c : ℝ) (hc : c ≠ 0) (z : Z) :
    nondegenerateTensor (show NativeAlt V 2 from
      nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm) (z,0)) := by
  let S : NativeAlt V 2 := nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm) (z,0)
  let X := (nativeCouplingCylinderAction a).generator (z,0)
  have hX (v : V) : S ![X,v] = c*v.2 :=
    nativeCouplingCylinder_contract P Ω θ c (z,0) v
  intro u hu
  have ht : u.2 = 0 := by
    have hx := alternatingTwo_flip S X u
    rw [hu X,hX] at hx
    have hx' : c*u.2 = 0 := by linarith
    exact (mul_eq_zero.mp hx').resolve_left hc
  have hU : u = (u.1,0) := Prod.ext rfl ht
  have hLa : P.projD z u.1 = 0 := by
    apply hΩ (P.proj z)
    intro v
    obtain ⟨w,hw⟩ := principalDerivative_surjective_at P z v
    have h := nativeCouplingCylinder_eval P.proj P.smooth Ω _ (nativeFormSmooth_smul c θ.smooth)
      (z,0) (u.1,0) (w,0)
    have ht := hu (w,0)
    rw [hU] at ht
    change Form.eval₂ (nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm)) (z,0) (u.1,0) (w,0) = 0 at ht
    rw [h] at ht
    change Form.eval₂ Ω (P.proj z) (P.projD z u.1) (P.projD z w) - 0 * _ + _ * 0 - _ * 0 = 0 at ht
    simpa only [hw,zero_mul,mul_zero,sub_zero,add_zero] using ht
  obtain ⟨r,hr⟩ := P.kernel z u.1 hLa
  have h_u : u = r • X := by
    change u = r • (nativeCouplingCylinderAction a).generator (z,0)
    rw [nativeCouplingCylinderAction_generator]
    apply Prod.ext
    · exact hr
    · change u.2 = r * 0
      rw [ht,mul_zero]
  let T : V := (0,1)
  have hh := (tensorLeftRow S T).map_smul r X
  change tensorLeftRow S T (r • X) = r * tensorLeftRow S T X at hh
  rw [tensorLeftRow_apply,tensorLeftRow_apply,hX] at hh
  have hfinish := hu T
  rw [h_u,hh] at hfinish
  change r * (c * 1) = 0 at hfinish
  rw [mul_one] at hfinish
  have hr0 := (mul_eq_zero.mp hfinish).resolve_right hc
  rw [h_u,hr0,zero_smul]

private theorem variableScale_smooth {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]
    (q : M → ℝ) (hq : ContMDiff 𝓘(ℝ,H) IR ∞ q) (α : Form H M 1) (hα : α.IsSmooth) :
    (show Form H M 1 from fun p => q p • α p).IsSmooth := by
  intro p
  let e := chartAt H p
  have he : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hq' : ContDiffOn ℝ ∞ (q ∘ e.symm) e.target := (hq.comp_contMDiffOn he).contDiffOn
  have H' : Form.inChart (show Form H M 1 from fun p => q p • α p) p =
      fun y => (q ∘ e.symm) y • Form.inChart α p y := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [H']
  exact hq'.smul (hα p)

/-- Smoothness of the exact native reference, not an additional
assumption added to the Moser comparison. -/
theorem nativeCouplingCylinder_modelSmooth
    (P : NativeCircleProjection (F := F) a B) (Ω : Form F B 2) (hΩ : Ω.IsSmooth)
    (α : Form E Z 1) (hα : α.IsSmooth) :
    (nativeCouplingCylinderForm P.proj Ω α).IsSmooth := by
  have hF : ContMDiff IC IZ ∞ (@Prod.fst Z ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hS : ContMDiff IC IR ∞ (@Prod.snd Z ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have h1 := nativePullback_isSmooth Ω hΩ (P.smooth.comp hF)
  let α₀ : Form V N 1 := Form.pullback (E := V) Prod.fst α
  have hα₀ : α₀.IsSmooth := nativePullback_isSmooth α hα hF
  have hd := nativeExteriorDerivative_isSmooth _ (variableScale_smooth Prod.snd hS α₀ hα₀)
  change (Form.pullback (E := V) (P.proj ∘ Prod.fst) Ω -
    (show Form V N 1 from fun p => p.2 • α₀ p).exteriorDerivative).IsSmooth
  rw [sub_eq_add_neg]
  exact nativeFormSmooth_add h1 (by simpa only [neg_one_smul] using nativeFormSmooth_smul (-1) hd)

variable [FiniteDimensional ℝ E] [CompactSpace Z]

/-- The verified common strip for the literal book coupling form
and a genuine comparison form on that cylinder. The latter still
has to be constructed by the actual collar in Lemma 30.6. -/
theorem nativeBookCoupling_uniform_interpolation
    (P : NativeCircleProjection (F := F) a B) (Ω : Form F B 2)
    (hΩs : Ω.IsSmooth) (hΩn : Ω.IsNondegenerate) (θ : NativeCircleConnection a)
    (A : Form V N 2) (hA : A.IsSmooth)
    (hCenter : Form.pullback (E := E) (nativeCouplingSlice 0)
        (nativeCouplingCylinderForm P.proj Ω ((2*Real.pi : ℝ)⁻¹ • θ.oneForm)) =
      Form.pullback (E := E) (nativeCouplingSlice 0) A)
    (hMoment : ∀ (z : Z) (v : V), Form.eval₂ A (z,0)
      (nativeCouplingPeriodOneGenerator a (z,0)) v = v.2) :
    ∃ ε > 0, ∀ (s : ℝ), s ∈ Icc 0 1 → ∀ (z : Z) (x : ℝ), |x| < ε →
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms
        (nativeCouplingCylinderForm P.proj Ω ((2*Real.pi : ℝ)⁻¹ • θ.oneForm)) A s (z,x)) := by
  let c : ℝ := (2*Real.pi : ℝ)⁻¹
  let S := nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm)
  let X (z : Z) := (2*Real.pi : ℝ) • a.generator z
  have hc : c ≠ 0 := inv_ne_zero (by positivity)
  have hX (z : Z) : nativeCouplingPeriodOneGenerator a (z,0) = (X z,0) := by
    rw [nativeCouplingPeriodOneGenerator_eq,nativeCouplingCylinderAction_generator]
    apply Prod.ext
    · rfl
    · change (2*Real.pi : ℝ) * 0 = 0
      rw [mul_zero]
  refine nativeAffineCylinder_uniform_of_center S A X
    (nativeCouplingCylinder_modelSmooth P Ω hΩs _ (nativeFormSmooth_smul c θ.smooth)) hA
    (nativeCouplingCylinder_nondegenerate_zero P Ω hΩn θ c hc) hCenter ?_ ?_
  · intro z v
    rw [← hX]
    have hq : ContMDiff IC IR ∞ (@Prod.snd Z ℝ) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd
    have hd : (mfderiv IC IR (@Prod.snd Z ℝ) (z,0) : V →L[ℝ] ℝ) =
        ContinuousLinearMap.snd ℝ E ℝ := by
      rw [modelWithCornersSelf_prod]
      exact mfderiv_snd
    change Form.eval₂ (nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm)) (z,0)
      (nativeCouplingPeriodOneGenerator a (z,0)) v = v.2
    have he := nativeFunctionForm_derivative_eval (@Prod.snd Z ℝ) hq ((z,0) : N) v
    have hD := DFunLike.congr_fun hd v
    exact (nativeCouplingCylinder_bookMoment P Ω θ (z,0) v).trans (he.trans hD)
  · intro z v
    rw [← hX]
    exact hMoment z v

end ActualReference

end CannasHarness.Smooth.Ch30NativeMoser
