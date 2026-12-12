import CannasHarness.Chapter27DisconnectedPlanesSymplectic
import CannasHarness.CodexAIGCSelectedStatements
import CannasHarness.Chapter29StandardCircleProductManifold

/-! The exact stock two-torus rotates the two actual components
independently. Each global group element preserves the native form,
and both independent coordinates are detected by global effectivity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27DisconnectedRefutation
open CannasHarness.Chapter29StandardCircleProductManifold

abbrev Torus₂ := Fin 2 → Circle
abbrev Real₂ := CircleProductModel (Fin 2)
local instance : ChartedSpace Real₂ Torus₂ := standardCircleProductChartedSpace (Fin 2)

def phase (i : Fin 2) (g : Torus₂) : ℂ := g i

theorem phase_smooth (i : Fin 2) : ContMDiff 𝓘(ℝ,Real₂) 𝓘(ℝ,ℂ) ∞ (phase i) :=
  contMDiff_pi_space.mp (standardCircleProduct_complex_coe_contMDiff (Fin 2)) i

def phaseLinear (i : Fin 2) (g : Torus₂) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (phase i g)

theorem phaseLinear_apply (i : Fin 2) (g : Torus₂) (u : ℂ) :
    phaseLinear i g u=phase i g*u := rfl

def rotate (g : Torus₂) : Planes → Planes :=
  Sum.elim (Sum.inl ∘ phaseLinear 0 g) (Sum.inr ∘ phaseLinear 1 g)

theorem rotate_inl (g : Torus₂) (u : ℂ) :
    rotate g (Sum.inl u)=Sum.inl (phase 0 g*u) := rfl

theorem rotate_inr (g : Torus₂) (u : ℂ) :
    rotate g (Sum.inr u)=Sum.inr (phase 1 g*u) := rfl

theorem rotate_fixed_smooth (g : Torus₂) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (rotate g) :=
  (ContMDiff.inl.comp (phaseLinear 0 g).contMDiff).sumElim
    (ContMDiff.inr.comp (phaseLinear 1 g).contMDiff)

theorem rotate_joint_smooth :
    ContMDiff (𝓘(ℝ,Real₂).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
      (fun q : Torus₂ × Planes ↦ rotate q.1 q.2) := by
  let rejoin : Planes → ℂ := Sum.elim id id
  have hRejoin : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ rejoin :=
    contMDiff_id.sumElim contMDiff_id
  have hc : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
      (fun u : ℂ × ℂ ↦ u.1*u.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff
  have hProduct (i : Fin 2) :
      ContMDiff (𝓘(ℝ,Real₂).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
        (fun q : Torus₂ × Planes ↦ phase i q.1 * rejoin q.2) :=
    hc.comp (((phase_smooth i).comp contMDiff_fst).prodMk (hRejoin.comp contMDiff_snd))
  intro q
  obtain ⟨g,z⟩ := q
  cases z with
  | inl z =>
      apply ((ContMDiff.inl.comp (hProduct 0)).contMDiffAt :
        ContMDiffAt (𝓘(ℝ,Real₂).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
          (fun q : Torus₂ × Planes ↦ Sum.inl (phase 0 q.1 * rejoin q.2))
          (g, Sum.inl z)).congr_of_eventuallyEq
      have ho : IsOpen ((Prod.snd : Torus₂ × Planes → Planes) ⁻¹' range (Sum.inl : ℂ→Planes)) :=
        isOpen_range_inl.preimage continuous_snd
      filter_upwards [ho.mem_nhds (x := (g,Sum.inl z)) ⟨z,rfl⟩] with v hv
      obtain ⟨x,hx⟩ := hv
      change Sum.inl x=v.2 at hx
      rw [← hx, rotate_inl]
      simp [Function.comp_apply, rejoin, ← hx]
  | inr z =>
      apply ((ContMDiff.inr.comp (hProduct 1)).contMDiffAt :
        ContMDiffAt (𝓘(ℝ,Real₂).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
          (fun q : Torus₂ × Planes ↦ Sum.inr (phase 1 q.1 * rejoin q.2))
          (g, Sum.inr z)).congr_of_eventuallyEq
      have ho : IsOpen ((Prod.snd : Torus₂ × Planes → Planes) ⁻¹' range (Sum.inr : ℂ→Planes)) :=
        isOpen_range_inr.preimage continuous_snd
      filter_upwards [ho.mem_nhds (x := (g,Sum.inr z)) ⟨z,rfl⟩] with v hv
      obtain ⟨x,hx⟩ := hv
      change Sum.inr x=v.2 at hx
      rw [← hx, rotate_inr]
      simp [Function.comp_apply, rejoin, ← hx]

/-- Actual smooth action, with the original manifold, torus, and laws. -/
def separatePhaseAction : SmoothAction Real₂ Torus₂ ℂ Planes where
  action := rotate
  one p := by
    cases p <;> simp [rotate_inl,rotate_inr,phase]
  mul g h p := by
    cases p <;> simp [rotate_inl,rotate_inr,phase, mul_assoc]
  smooth := rotate_joint_smooth

theorem planeArea_phase_invariant (i : Fin 2) (g : Torus₂) (u v : ℂ) :
    planeAreaBilinear (phaseLinear i g u) (phaseLinear i g v)=planeAreaBilinear u v := by
  rw [planeAreaBilinear_eval, planeAreaBilinear_eval, phaseLinear_apply, phaseLinear_apply]
  have hN : (phase i g).re^2+(phase i g).im^2=1 := by
    simpa only [phase, Complex.normSq_apply,pow_two] using Circle.normSq_coe (g i)
  calc
    _ = ((phase i g).re^2+(phase i g).im^2)*
        (u.re*v.im-u.im*v.re) := by
      simp only [Complex.mul_re,Complex.mul_im]
      ring
    _ = _ := by rw [hN,one_mul]

theorem rotate_derivative_inl (g : Torus₂) (z : ℂ) :
    (show ℂ →L[ℝ] ℂ from
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (rotate g) (Sum.inl z))=phaseLinear 0 g := by
  have hL : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inl : ℂ → Planes) z
      (ContinuousLinearMap.id ℝ ℂ) := hasMFDerivAt_inl (p:=(Sum.inl z : Planes)) (q:=z)
  have h₁ := mfderiv_comp z ((rotate_fixed_smooth g).mdifferentiableAt (by simp)) hL.mdifferentiableAt
  have hR : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inl : ℂ → Planes) (phaseLinear 0 g z)
      (ContinuousLinearMap.id ℝ ℂ) := hasMFDerivAt_inl (p:=(Sum.inl z : Planes))
  have h₂ := hR.comp z (phaseLinear 0 g).hasFDerivAt.hasMFDerivAt
  have he : rotate g ∘ Sum.inl = Sum.inl ∘ phaseLinear 0 g := rfl
  let F : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (rotate g) (Sum.inl z)
  let C : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (rotate g ∘ Sum.inl) z
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inl : ℂ → Planes) z
  have hCB : C=F.comp B := h₁
  have hB : B=ContinuousLinearMap.id ℝ ℂ := hL.mfderiv
  have hC : C=(ContinuousLinearMap.id ℝ ℂ).comp (phaseLinear 0 g) :=
    (congrArg (fun f : ℂ → Planes =>
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z)) he).trans h₂.mfderiv
  change F=phaseLinear 0 g
  calc
    F = F.comp B := by rw [hB,ContinuousLinearMap.comp_id]
    _ = C := hCB.symm
    _ = phaseLinear 0 g := hC.trans (ContinuousLinearMap.id_comp _)

theorem rotate_derivative_inr (g : Torus₂) (z : ℂ) :
    (show ℂ →L[ℝ] ℂ from
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (rotate g) (Sum.inr z))=phaseLinear 1 g := by
  have hL : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inr : ℂ → Planes) z
      (ContinuousLinearMap.id ℝ ℂ) := hasMFDerivAt_inr (p:=(Sum.inr z : Planes))
  have h₁ := mfderiv_comp z ((rotate_fixed_smooth g).mdifferentiableAt (by simp)) hL.mdifferentiableAt
  have hR : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inr : ℂ → Planes) (phaseLinear 1 g z)
      (ContinuousLinearMap.id ℝ ℂ) := hasMFDerivAt_inr (p:=(Sum.inr z : Planes))
  have h₂ := hR.comp z (phaseLinear 1 g).hasFDerivAt.hasMFDerivAt
  have he : rotate g ∘ Sum.inr = Sum.inr ∘ phaseLinear 1 g := rfl
  let F : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (rotate g) (Sum.inr z)
  let C : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (rotate g ∘ Sum.inr) z
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inr : ℂ → Planes) z
  have hCB : C=F.comp B := h₁
  have hB : B=ContinuousLinearMap.id ℝ ℂ := hL.mfderiv
  have hC : C=(ContinuousLinearMap.id ℝ ℂ).comp (phaseLinear 1 g) :=
    (congrArg (fun f : ℂ → Planes =>
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z)) he).trans h₂.mfderiv
  change F=phaseLinear 1 g
  calc
    F = F.comp B := by rw [hB,ContinuousLinearMap.comp_id]
    _ = C := hCB.symm
    _ = phaseLinear 1 g := hC.trans (ContinuousLinearMap.id_comp _)

theorem separatePhaseAction_symplectic : separatePhaseAction.IsSymplectic planesSymplectic := by
  intro g
  funext p
  ext v
  change (Fin 2 → ℂ) at v
  change planeArea (fun i ↦
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (rotate g) p) (v i)) = planeArea v
  cases p with
  | inl z =>
      exact (congrArg (fun L : ℂ →L[ℝ] ℂ => planeArea (fun i => L (v i)))
        (rotate_derivative_inl g z)).trans (planeArea_phase_invariant 0 g (v 0) (v 1))
  | inr z =>
      exact (congrArg (fun L : ℂ →L[ℝ] ℂ => planeArea (fun i => L (v i)))
        (rotate_derivative_inr g z)).trans (planeArea_phase_invariant 1 g (v 0) (v 1))

theorem separatePhaseAction_effective :
    ∀ g : Torus₂, (∀ p : Planes, separatePhaseAction.action g p=p) → g=1 := by
  intro g hg
  have hl : phase 0 g*1=1 := Sum.inl.inj (hg (Sum.inl 1))
  have hr : phase 1 g*1=1 := Sum.inr.inj (hg (Sum.inr 1))
  funext i
  apply Subtype.ext
  fin_cases i
  · exact (mul_one _).symm.trans hl
  · exact (mul_one _).symm.trans hr

#print axioms phase_smooth
#print axioms rotate_joint_smooth
#print axioms separatePhaseAction
#print axioms rotate_derivative_inl
#print axioms rotate_derivative_inr
#print axioms separatePhaseAction_symplectic
#print axioms separatePhaseAction_effective
end CannasHarness.Smooth.Ch27DisconnectedRefutation
