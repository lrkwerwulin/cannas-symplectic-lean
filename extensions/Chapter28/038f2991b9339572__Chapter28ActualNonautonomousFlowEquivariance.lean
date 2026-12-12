import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff

namespace CannasHarness.Chapter28ActualNonautonomousFlowEquivariance

variable {E M G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => (ModelWithCorners.prod IR IE)

/-- Native smoothness of the true unit clock + a smooth zero-clock
suspension. Both sections have the same actual base point. -/
theorem actualUnitClockSmooth
    (W:ℝ→M→E)
    (hZero:ContMDiff IP (IP).tangent ∞
      (fun z:ℝ×M↦(⟨z,(0,W z.1 z.2)⟩:TangentBundle IP (ℝ×M)))) :
    ContMDiff IP (IP).tangent ∞
      (fun z:ℝ×M↦(⟨z,(1,W z.1 z.2)⟩:TangentBundle IP (ℝ×M))) := by
  have hOne : ContMDiff IP (IR).tangent ∞
      (fun z:ℝ×M↦(⟨z.1,(1:ℝ)⟩:TangentBundle IR ℝ)) := by
    have hPair : ContMDiff IP ((IR).prod IR) ∞
        (fun z:ℝ×M↦(show ModelProd ℝ ℝ from (z.1,(1:ℝ)))) := by
      rw [←modelWithCornersSelf_prod]
      have hf : ContMDiff IP IR ∞ (fun z:ℝ×M↦z.1) := contMDiff_fst
      have hc : ContMDiff IP IR ∞ (fun _:ℝ×M↦(1:ℝ)) := contMDiff_const
      exact hf.prodMk_space hc
    change ContMDiff IP (IR).tangent ∞
      ((tangentBundleModelSpaceDiffeomorph IR (⊤:ℕ∞)).symm ∘
        (fun z:ℝ×M↦(show ModelProd ℝ ℝ from (z.1,(1:ℝ)))))
    exact (tangentBundleModelSpaceDiffeomorph IR (⊤:ℕ∞)).symm.contMDiff.comp hPair
  have hNull : ContMDiff IP (IE).tangent ∞
      (fun z:ℝ×M↦(⟨z.2,0⟩:TangentBundle IE M)) :=
    (contMDiff_zeroSection ℝ (TangentSpace IE)).comp contMDiff_snd
  have hClock : ContMDiff IP (IP).tangent ∞
      (fun z:ℝ×M↦(⟨z,((1:ℝ),(0:E))⟩:TangentBundle IP (ℝ×M))) :=
    (contMDiff_equivTangentBundleProd_symm (I:=IR) (I':=IE) (n:=∞)).comp (hOne.prodMk hNull)
  have h := hClock.add_section hZero
  have heq :
      (fun z:ℝ×M↦(⟨z,((1:ℝ),(0:E))+(0,W z.1 z.2)⟩:TangentBundle IP (ℝ×M))) =
      (fun z:ℝ×M↦(⟨z,(1,W z.1 z.2)⟩:TangentBundle IP (ℝ×M))) := by
    funext z
    exact congrArg (fun v:ℝ×E↦(⟨z,v⟩:TangentBundle IP (ℝ×M)))
      (Prod.ext (add_zero 1) (zero_add (W z.1 z.2)))
  change ContMDiff IP (IP).tangent ∞ _ at h
  rw [←heq]
  exact h

omit [IsManifold IE ∞ M] in
/-- Real-time manifold curves satisfy the autonomous suspended ODE
with true scalar clock speed one, not just a formal derivative at one. -/
private theorem actualLift_integral
    (W:ℝ→M→E) (f:ℝ→M) (hDiff:MDifferentiable IR IE f)
    (a b:ℝ)
    (hD:∀t∈Ioo a b,(mfderiv IR IE f t:ℝ→L[ℝ]E) (1:ℝ)=W t (f t)) :
    IsMIntegralCurveOn (I:=IP) (fun t:ℝ↦(t,f t))
      (fun z:ℝ×M↦(1,W z.1 z.2)) (Ioo a b) := by
  intro t ht
  let D : ℝ→L[ℝ]E := mfderiv IR IE f t
  have hh := (hasMFDerivAt_id (I:=IR) t).prodMk (hDiff t).hasMFDerivAt
  have hEq :
      (ContinuousLinearMap.id ℝ ℝ).prod D =
        (1:ℝ→L[ℝ]ℝ).smulRight ((1:ℝ),W t (f t)) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Prod.ext
    · change u=u*1
      exact (mul_one u).symm
    · change D u=u•W t (f t)
      rw [← hD t ht]
      change D u=u•D 1
      simpa only [smul_eq_mul,mul_one] using (D.map_smul u (1:ℝ))
  have hh' := hh.congr_mfderiv hEq
  exact hh'.hasMFDerivWithinAt

/-- Actual native uniqueness for the nonautonomous flows of an
equivariant field. The lifted comparison curves are actual integral
curves at every time of the open interval, sharing the same initial
point at zero. No equivariance of a chosen earlier flow is assumed. -/
theorem actualNonautonomousFlow_equivariant [T2Space M]
    (W:ℝ→M→E)
    (hZero:ContMDiff IP (IP).tangent ∞
      (fun z:ℝ×M↦(⟨z,(0,W z.1 z.2)⟩:TangentBundle IP (ℝ×M))))
    (F:ℝ×M→M) (hF:ContMDiff IP IE ∞ F) (hStarts:∀p:M,F (0,p)=p)
    (a b:ℝ) (h0:(0:ℝ)∈Ioo a b)
    (hODE:∀t∈Ioo a b,∀p:M,
      (mfderiv IR IE (fun s:ℝ↦F (s,p)) t:ℝ→L[ℝ]E) (1:ℝ)=W t (F (t,p)))
    (ψ:G→M→M) (hψ:∀g:G,ContMDiff IE IE ∞ (ψ g))
    (hW:∀(g:G)(t:ℝ)(p:M),
      W t (ψ g p)=(mfderiv IE IE (ψ g) p:E→L[ℝ]E) (W t p)) :
    ∀t∈Ioo a b,∀(g:G)(p:M),F (t,ψ g p)=ψ g (F (t,p)) := by
  intro t ht g p
  have hCur (q:M) : ContMDiff IR IE ∞ (fun u:ℝ↦F (u,q)) :=
    hF.comp (contMDiff_id.prodMk (contMDiff_const (c:=q)))
  let f : ℝ→M := fun u↦F (u,ψ g p)
  let k : ℝ→M := fun u↦ψ g (F (u,p))
  have hDiff := fun q:M↦(hCur q).mdifferentiable (by simp)
  have hDiffK : MDifferentiable IR IE k :=
    ((hψ g).comp (hCur p)).mdifferentiable (by simp)
  have hDk (u:ℝ) (hu:u∈Ioo a b) :
      (mfderiv IR IE k u:ℝ→L[ℝ]E) (1:ℝ)=W u (k u) := by
    change (mfderiv IR IE ((ψ g) ∘ (fun s:ℝ↦F (s,p))) u:ℝ→L[ℝ]E) (1:ℝ) =
      W u (ψ g (F (u,p)))
    rw [mfderiv_comp u ((hψ g).mdifferentiable (by simp) _) (hDiff p u)]
    change (mfderiv IE IE (ψ g) (F (u,p)):E→L[ℝ]E)
      ((mfderiv IR IE (fun s:ℝ↦F (s,p)) u:ℝ→L[ℝ]E) (1:ℝ)) = W u (ψ g (F (u,p)))
    rw [hODE u hu p,hW]
  have h₁ := actualLift_integral W f (hDiff _) a b (fun u hu↦hODE u hu _)
  have h₂ := actualLift_integral W k hDiffK a b hDk
  have hs : ((0:ℝ),f 0)=((0:ℝ),k 0) := by
    apply congrArg (fun q:M↦((0:ℝ),q))
    change F (0,ψ g p)=ψ g (F (0,p))
    rw [hStarts,hStarts]
  have he := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (I:=IP) (t₀:=0) h0 ((actualUnitClockSmooth W hZero).of_le (by simp)) h₁ h₂ hs
  exact congrArg Prod.snd (he ht)

#print axioms actualUnitClockSmooth
#print axioms actualNonautonomousFlow_equivariant
end CannasHarness.Chapter28ActualNonautonomousFlowEquivariance
