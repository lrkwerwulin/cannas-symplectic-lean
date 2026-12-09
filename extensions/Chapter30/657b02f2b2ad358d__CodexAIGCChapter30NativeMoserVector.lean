import CannasHarness.CodexAIGCChapter30NativeMoserCenterBlend
import CannasHarness.CodexAIGCChapter30NativeMoserRelativePrimitive

/-! A pointwise Moser equation on the actual product strip in
Cannas Lemma 30.6. Its unique solution is tangent to the moment levels,
vanishes on the central level, and is equivariant. No flow is asserted. -/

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

namespace CannasHarness.Smooth.Ch30NativeMoser

section Linear

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H]

private def moserContraction (T : NativeAlt H 2) : H →ₗ[ℝ] Module.Dual ℝ H :=
  LinearMap.toContinuousLinearMap.symm.toLinearMap.comp
    (nativeOneCovector.toLinearMap.comp T.curryLeft.toLinearMap)

private theorem moserContraction_apply (T : NativeAlt H 2) (u v : H) :
    moserContraction T u v = T ![u,v] := by
  change nativeOneCovector (T.curryLeft u) v = _
  rw [nativeOneCovector_apply,curryLeft_apply_apply]

private theorem moserContraction_injective (T : NativeAlt H 2) (hT : nondegenerateTensor T) :
    Injective (moserContraction T) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  apply hT u
  intro v
  rw [← moserContraction_apply]
  exact LinearMap.congr_fun hu v

/-- Left contraction by a genuine nondegenerate alternating tensor
is an isomorphism onto the actual algebraic dual in finite dimension. -/
def nativeMoserContractionEquiv (T : NativeAlt H 2) (hT : nondegenerateTensor T) :
    H ≃ₗ[ℝ] Module.Dual ℝ H :=
  LinearEquiv.ofBijective (moserContraction T)
    ⟨moserContraction_injective T hT,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq.symm)).mp
        (moserContraction_injective T hT)⟩

/-- The unique vector solving the literal signed Moser equation. -/
def nativeMoserTensorSolve (T : NativeAlt H 2) (hT : nondegenerateTensor T)
    (η : NativeAlt H 1) : H :=
  (nativeMoserContractionEquiv T hT).symm (-(nativeOneCovector η).toLinearMap)

theorem nativeMoserTensorSolve_equation (T : NativeAlt H 2) (hT : nondegenerateTensor T)
    (η : NativeAlt H 1) (v : H) :
    T ![nativeMoserTensorSolve T hT η,v] = -η ![v] := by
  have h := (nativeMoserContractionEquiv T hT).apply_symm_apply (-(nativeOneCovector η).toLinearMap)
  have hv := LinearMap.congr_fun h v
  change moserContraction T (nativeMoserTensorSolve T hT η) v = -(nativeOneCovector η v) at hv
  rwa [moserContraction_apply,nativeOneCovector_apply] at hv

theorem nativeMoserTensorSolve_unique (T : NativeAlt H 2) (hT : nondegenerateTensor T)
    (η : NativeAlt H 1) (u : H) (hu : ∀ v, T ![u,v] = -η ![v]) :
    u = nativeMoserTensorSolve T hT η := by
  apply (nativeMoserContractionEquiv T hT).injective
  apply LinearMap.ext
  intro v
  change moserContraction T u v = moserContraction T (nativeMoserTensorSolve T hT η) v
  rw [moserContraction_apply,moserContraction_apply,hu,nativeMoserTensorSolve_equation]

end Linear

section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance vectorCylinderCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance vectorCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ)
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ
local notation "IC" => 𝓘(ℝ,E × ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- The actual second projection on the strip. -/
def nativeStripMoserMoment (p : S) : ℝ := p.val.2

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeStripMoserMoment_smooth :
    ContMDiff IC IR ∞ (nativeStripMoserMoment (Z := Z) ε) := by
  have h : ContMDiff IC IR ∞ (@Prod.snd Z ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  exact h.comp contMDiff_subtype_val

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeStripMoserMoment_deriv (p : S) (v : V) :
    (mfderiv IC IR (nativeStripMoserMoment ε) p : V →L[ℝ] ℝ) v = v.2 := by
  have h : MDifferentiableAt IC IR (@Prod.snd Z ℝ) p.val := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have hD : (mfderiv IC IR (@Prod.snd Z ℝ) p.val : V →L[ℝ] ℝ) =
      ContinuousLinearMap.snd ℝ E ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have hf : MDifferentiableAt IC IR (nativeStripMoserMoment (Z := Z) ε) p :=
    ((nativeStripMoserMoment_smooth (E := E) (Z := Z) ε) p).mdifferentiableAt (by simp)
  have hR : (mfderiv IC IR (nativeStripMoserMoment ε) p : V →L[ℝ] ℝ) =
      (mfderiv IC IR (@Prod.snd Z ℝ) p.val : V →L[ℝ] ℝ) := by
    rw [hf.mfderiv,h.mfderiv]
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ,
      writtenInExtChartAt,extChartAt_coe,extChartAt_coe_symm,
      modelWithCornersSelf_coe_symm,id_comp,comp_id]
    have he := (nativeMoserStrip (Z := Z) ε).chartAt_subtype_val_symm_eventuallyEq
      (H := V) (x := p)
    have he' := he.fun_comp ((chartAt ℝ p.val.2) ∘ (@Prod.snd Z ℝ))
    exact he'.fderiv_eq.symm
  rw [hR,hD]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- The infinitesimal generator of the literal textbook time
parameter t ↦ exp(2πt), on the actual open strip. -/
def nativeStripMoserPeriodOneGenerator (a : NativeCircleAction E Z) (p : S) : V :=
  (mfderiv IR IC (fun t : ℝ => (nativeMoserStripAction ε a).act
    (Circle.exp ((2*Real.pi)*t)) p) 0 : ℝ →L[ℝ] V) (1 : ℝ)

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeStripMoserPeriodOneGenerator_eq (a : NativeCircleAction E Z) (p : S) :
    nativeStripMoserPeriodOneGenerator ε a p =
      (2*Real.pi : ℝ) • (nativeMoserStripAction ε a).generator p := by
  let b := nativeMoserStripAction ε a
  let f : ℝ → ℝ := fun t => (2*Real.pi)*t
  have hf : HasFDerivAt f ((2*Real.pi : ℝ) • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_mul _
  have h0 : f 0 = 0 := mul_zero _
  have h := mfderiv_comp_of_eq ((b.orbitCurve_smooth p 0).mdifferentiableAt (by simp))
    hf.differentiableAt.mdifferentiableAt h0
  rw [mfderiv_eq_fderiv,hf.fderiv,h0] at h
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  let L : ℝ →L[ℝ] V := mfderiv IR IC (b.orbitCurve p) 0
  change nativeStripMoserPeriodOneGenerator ε a p = L ((2*Real.pi : ℝ) • (1 : ℝ)) at h1
  exact h1.trans (L.map_smul (2*Real.pi : ℝ) 1)

variable [FiniteDimensional ℝ E]

/-- An actual pointwise vector section throughout the verified
nondegenerate strip, for all s in the closed Moser time interval. -/
def nativeStripMoserVector (A B : Form V S 2)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (p : S) : TangentSpace IC p :=
  nativeMoserTensorSolve (H := V) (nativeAffineTwoForms A B s.val p) (hND s.val s.property p)
    (nativeStripRelativePrimitive ε (B - A) p)

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeStripMoserVector_equation (A B : Form V S 2)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (p : S) (v : V) :
    Form.eval₂ (nativeAffineTwoForms A B s.val) p
      (nativeStripMoserVector ε A B hND s p) v =
      -Form.eval₁ (nativeStripRelativePrimitive ε (B-A)) p v :=
  nativeMoserTensorSolve_equation (H := V) _ _ _ v

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeStripMoserVector_unique (A B : Form V S 2)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (p : S) (u : TangentSpace IC p)
    (hu : ∀ v : V, Form.eval₂ (nativeAffineTwoForms A B s.val) p u v =
      -Form.eval₁ (nativeStripRelativePrimitive ε (B-A)) p v) :
    u = nativeStripMoserVector ε A B hND s p :=
  nativeMoserTensorSolve_unique (H := V) _ _ _ u hu

/-- The initial moment coordinate is not in motion: its genuine
differential vanishes on the solved vector, because its normalized
orbit vector contracts the affine forms and the primitive is horizontal. -/
theorem nativeStripMoserVector_levelTangent (a : NativeCircleAction E Z) (A B : Form V S 2)
    (hΔ : (B-A).IsSmooth)
    (hD : (nativeMoserStripAction ε a).Horizontal (B-A))
    (hA : ∀ (p : S) (v : V), Form.eval₂ A p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hB : ∀ (p : S) (v : V), Form.eval₂ B p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (p : S) :
    (mfderiv IC IR (nativeStripMoserMoment ε) p : V →L[ℝ] ℝ)
      (nativeStripMoserVector ε A B hND s p) = 0 := by
  let X : V := nativeStripMoserPeriodOneGenerator ε a p
  let Y : V := nativeStripMoserVector ε A B hND s p
  let T : NativeAlt V 2 := nativeAffineTwoForms A B s.val p
  let η : NativeAlt V 1 := nativeStripRelativePrimitive ε (B-A) p
  rw [nativeStripMoserMoment_deriv]
  have hTX : T ![X,Y] = Y.2 := by
    change (1-s.val) * Form.eval₂ A p X Y + s.val * Form.eval₂ B p X Y = Y.2
    rw [hA,hB]
    ring
  have hη : η ![X] = 0 := by
    have hr := nativeStripRelativePrimitive_horizontal ε a (B-A) hΔ hD
      p ![(nativeMoserStripAction ε a).generator p] 0 rfl
    have hX : X = (2*Real.pi : ℝ) • (nativeMoserStripAction ε a).generator p :=
      nativeStripMoserPeriodOneGenerator_eq ε a p
    change η ![(nativeMoserStripAction ε a).generator p] = 0 at hr
    rw [hX,← nativeOneCovector_apply,_root_.map_smul,nativeOneCovector_apply,hr,smul_zero]
  have he : T ![Y,X] = -η ![X] := nativeStripMoserVector_equation ε A B hND s p X
  rw [hη,neg_zero] at he
  have hr := alternatingTwo_flip T X Y
  rw [hTX,he] at hr
  change Y.2 = 0
  linarith only [hr]

/-- Vanishing on the center as a true tangent vector, not only
modulo the orbit or after projecting to the moment coordinate. -/
theorem nativeStripMoserVector_center (hε : 0 < ε) (A B : Form V S 2)
    (hΔ : (B-A).IsSmooth)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (z : Z) :
    nativeStripMoserVector ε A B hND s (nativeStripZero ε hε z) = 0 := by
  symm
  apply nativeStripMoserVector_unique ε A B hND
  intro v
  have h := nativeStripRelativePrimitive_value_zero ε hε (B-A) hΔ z
  change (show NativeAlt V 2 from nativeAffineTwoForms A B s.val (nativeStripZero ε hε z))
    ![0,v] = -(show NativeAlt V 1 from nativeStripRelativePrimitive ε (B-A)
      (nativeStripZero ε hε z)) ![v]
  rw [h]
  let T : NativeAlt V 2 := nativeAffineTwoForms A B s.val (nativeStripZero ε hε z)
  have hz : T ![(0:V),v] = 0 := T.map_coord_zero (m := ![(0:V),v]) 0 rfl
  exact hz.trans (show -(0 : ℝ) = 0 from neg_zero).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem stripTranslate_surjective (a : NativeCircleAction E Z) (g : Circle) (p : S) :
    Function.Surjective ((nativeMoserStripAction ε a).translateD g p) := by
  let b := nativeMoserStripAction ε a
  let f := b.act g
  let j := b.act g⁻¹
  have hJ : j (f p) = p := by
    change b.act g⁻¹ (b.act g p) = p
    rw [b.mul,inv_mul_cancel,b.unit]
  have hF : f ∘ j = (id : S → S) := funext fun q => by
    change b.act g (b.act g⁻¹ q) = q
    rw [b.mul,mul_inv_cancel,b.unit]
  have h := mfderiv_comp_of_eq ((b.translate_smooth g p).mdifferentiableAt (by simp))
    ((b.translate_smooth g⁻¹ (f p)).mdifferentiableAt (by simp)) hJ
  rw [hF,mfderiv_id] at h
  have h' : ContinuousLinearMap.id ℝ V =
      (b.translateD g (j (f p))).comp (b.translateD g⁻¹ (f p)) := h
  rw [hJ] at h'
  intro v
  exact ⟨b.translateD g⁻¹ (f p) v,(DFunLike.congr_fun h' v).symm⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem actionInvariant_eval_one (b : NativeCircleAction V S) (A : Form V S 1)
    (hA : b.Invariant A) (g : Circle) (p : S) (u : V) :
    Form.eval₁ A (b.act g p) (b.translateD g p u) = Form.eval₁ A p u := by
  have h := DFunLike.congr_fun (congrFun (hA g) p) ![u]
  have hu : (fun i => b.translateD g p (![u] i)) = ![b.translateD g p u] := by
    funext i
    fin_cases i
    rfl
  change A (b.act g p) (fun i => b.translateD g p (![u] i)) = _
    at h
  rw [hu] at h
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem actionInvariant_eval_two (b : NativeCircleAction V S) (A : Form V S 2)
    (hA : b.Invariant A) (g : Circle) (p : S) (u v : V) :
    Form.eval₂ A (b.act g p) (b.translateD g p u) (b.translateD g p v) = Form.eval₂ A p u v := by
  have h := DFunLike.congr_fun (congrFun (hA g) p) ![u,v]
  have hu : (fun i => b.translateD g p (![u,v] i)) = ![b.translateD g p u,b.translateD g p v] := by
    funext i
    fin_cases i <;> rfl
  change A (b.act g p) (fun i => b.translateD g p (![u,v] i)) = _ at h
  rw [hu] at h
  exact h

/-- With actual invariant endpoints, the solution is transported by
the derivative of the actual circle action. The proof compares the
two genuine signed equations and uses uniqueness, not an averaged or
assumed vector field. -/
theorem nativeStripMoserVector_equivariant (a : NativeCircleAction E Z) (A B : Form V S 2)
    (hΔ : (B-A).IsSmooth)
    (hA : (nativeMoserStripAction ε a).Invariant A)
    (hB : (nativeMoserStripAction ε a).Invariant B)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (g : Circle) (p : S) :
    (nativeMoserStripAction ε a).translateD g p (nativeStripMoserVector ε A B hND s p) =
      nativeStripMoserVector ε A B hND s ((nativeMoserStripAction ε a).act g p) := by
  let b := nativeMoserStripAction ε a
  let η := nativeStripRelativePrimitive ε (B-A)
  have hD : b.Invariant (B-A) := by
    intro g
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    have h₁ := DFunLike.congr_fun (congrFun (hA g) p) v
    have h₂ := DFunLike.congr_fun (congrFun (hB g) p) v
    change A (b.act g p) (fun i => b.translateD g p (v i)) = A p v at h₁
    change B (b.act g p) (fun i => b.translateD g p (v i)) = B p v at h₂
    change B (b.act g p) (fun i => b.translateD g p (v i)) -
      A (b.act g p) (fun i => b.translateD g p (v i)) = B p v - A p v
    rw [h₁,h₂]
  have hη : b.Invariant η := nativeStripRelativePrimitive_invariant ε a (B-A) hΔ hD
  let Y : V := nativeStripMoserVector ε A B hND s p
  change b.translateD g p Y = _
  apply nativeStripMoserVector_unique ε A B hND
  intro v
  obtain ⟨w,rfl⟩ := stripTranslate_surjective ε a g p v
  change (1-s.val) * Form.eval₂ A (b.act g p) (b.translateD g p Y) (b.translateD g p w) +
    s.val * Form.eval₂ B (b.act g p) (b.translateD g p Y) (b.translateD g p w) =
    -Form.eval₁ η (b.act g p) (b.translateD g p w)
  rw [actionInvariant_eval_two ε b A hA,actionInvariant_eval_two ε b B hB,
    actionInvariant_eval_one ε b η hη]
  exact nativeStripMoserVector_equation ε A B hND s p w

end Strip
end CannasHarness.Smooth.Ch30NativeMoser
