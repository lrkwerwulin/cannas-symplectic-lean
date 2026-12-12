import CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualMarkedStabilizerDisk
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualStockLinearFrameDisk
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice

local notation "N" => (Unit⊕Unit)
local notation "C" => (Unit→Circle)
local notation "G" => (N→Circle)
local notation "E" => (Complex × Complex)
local notation "F" => (ℝ × (Unit→ℂ))
local notation "Iɢ" => 𝓘(ℝ,CircleProductModel N)
local notation "Iᴇ" => 𝓘(ℝ,E)
local notation "Iꜰ" => 𝓘(ℝ,F)
local notation "Iᶜ" => 𝓘(ℝ,ℂ)
local instance ambientTorus : ChartedSpace (CircleProductModel N) G :=
  standardCircleProductChartedSpace N

private def originalRotation : SmoothAction (CircleProductModel N) G E E where
  action g z := ((g (Sum.inl ()):ℂ)*z.1,(g (Sum.inr ()):ℂ)*z.2)
  one z := by simp
  mul g h z := by
    apply Prod.ext
    · change ((g (Sum.inl ())*h (Sum.inl ()):Circle):ℂ)*z.1=
        (g (Sum.inl ()):ℂ)*((h (Sum.inl ()):ℂ)*z.1)
      rw [Circle.coe_mul,mul_assoc]
    · change ((g (Sum.inr ())*h (Sum.inr ()):Circle):ℂ)*z.2=
        (g (Sum.inr ()):ℂ)*((h (Sum.inr ()):ℂ)*z.2)
      rw [Circle.coe_mul,mul_assoc]
  smooth := by
    letI := finrank_real_complex_fact'
    have hPhase (i:N) : ContMDiff Iɢ Iᶜ ∞ (fun g:G↦(g i:ℂ)) :=
      (contMDiff_coe_sphere («E»:=ℂ) (n:=1)).comp (standardCircleProduct_eval_contMDiff N i)
    have hMul : ContMDiff ((Iᶜ).prod Iᶜ) Iᶜ ∞ (fun q:E↦q.1*q.2) := by
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (contDiff_fst.mul contDiff_snd).contMDiff
    have l : ContMDiff ((Iɢ).prod Iᴇ) Iᶜ ∞ (fun q:G×E↦(q.1 (Sum.inl ()):ℂ)*q.2.1) :=
      hMul.comp (((hPhase (Sum.inl ())).comp contMDiff_fst).prodMk
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.comp contMDiff_snd))
    have r : ContMDiff ((Iɢ).prod Iᴇ) Iᶜ ∞ (fun q:G×E↦(q.1 (Sum.inr ()):ℂ)*q.2.2) :=
      hMul.comp (((hPhase (Sum.inr ())).comp contMDiff_fst).prodMk
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.comp contMDiff_snd))
    have h := l.prodMk r
    rw [←(show Iᴇ=((Iᶜ).prod Iᶜ) from modelWithCornersSelf_prod),
      chartedSpaceSelf_prod (H:=ℂ) (H':=ℂ)] at h
    exact h

private def p : E := (0,1)
private def B : Basis N ℤ (N→ℤ) := Pi.basisFun ℤ N
private def activeLift (c:C) : G := Sum.elim c (fun _↦1)

private theorem activeLift_fixed (c:C) : activeLift c∈originalRotation.stabilizer p := by
  change ((c ():ℂ)*0,(1:ℂ)*1)=((0:ℂ),(1:ℂ))
  simp

private def activeMark : originalRotation.stabilizer p ≃* C where
  toFun h i := h.val (Sum.inl i)
  invFun c := ⟨activeLift c,activeLift_fixed c⟩
  left_inv h := by
    apply Subtype.ext
    funext n
    cases n with
    | inl i => rfl
    | inr j =>
      cases j
      have hR := congrArg (fun z:E↦z.2) h.property
      change (h.val (Sum.inr ()):ℂ)*1=1 at hR
      rw [mul_one] at hR
      change (1:Circle)=h.val (Sum.inr ())
      apply Subtype.ext
      exact hR.symm
  right_inv c := rfl
  map_mul' _ _ := rfl

theorem rawActiveMark_realizes_literal_monomial (c:C) :
    (activeMark.symm c).val=actualMarkedActiveDiskMonomial B c := by
  funext n
  change activeLift c n=∏i:Unit,c i^(B (Sum.inl i) n)
  cases n with
  | inl i =>
    cases i
    simp [activeLift,B,Pi.basisFun_apply]
  | inr j =>
    cases j
    simp [activeLift,B,Pi.basisFun_apply]

private def rawMarkedFrame : F→L[ℝ]E :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Unit↦ℂ) ()).comp
      (ContinuousLinearMap.snd ℝ ℝ (Unit→ℂ))).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (Unit→ℂ)))

private theorem rawMarkedFrame_injective : Injective rawMarkedFrame := by
  intro x y h
  have h₁ : x.2 ()=y.2 () := congrArg (fun z:E↦z.1) h
  have h₂ : (x.1:ℂ)=(y.1:ℂ) := congrArg (fun z:E↦z.2) h
  exact Prod.ext (Complex.ofReal_injective h₂) (funext (fun i↦by cases i;exact h₁))

private theorem rawMarkedFrame_intertwines (c:C) (z:F) :
    rawMarkedFrame (actualStockTransverseRotation ℝ c z)=
      (mfderiv Iᴇ Iᴇ (originalRotation.action (actualMarkedActiveDiskMonomial B c)) p:E→L[ℝ]E)
        (rawMarkedFrame z) := by
  let A : E→L[ℝ]E := ((ContinuousLinearMap.mul ℝ ℂ) (c ():ℂ)).prodMap (ContinuousLinearMap.id ℝ ℂ)
  have hf : (originalRotation.action (actualMarkedActiveDiskMonomial B c):E→E)=A := by
    rw [←rawActiveMark_realizes_literal_monomial]
    funext w
    apply Prod.ext
    · rfl
    · change (1:ℂ)*w.2=w.2
      exact one_mul _
  have hd : HasFDerivAt (originalRotation.action (actualMarkedActiveDiskMonomial B c)) A p := by
    rw [hf]
    exact A.hasFDerivAt
  rw [hd.hasMFDerivAt.mfderiv]
  rfl

/-- A nonfixed ambient point (0,1) for two independent circles has
the actual one-circle stabilizer. The constructed true disk with
one real and one complex transverse direction has exactly the
given 3-real-dimensional original tangent embedding. -/
theorem raw_actual_nonfixed_stock_stabilizer_disk :
    (∃g:G,originalRotation.action g p≠p) ∧
    ∃(r:ℝ)(hr:0<r)(s:actualStockFrameOpenBall F r→E),
      ContMDiff Iꜰ Iᴇ ∞ s ∧ Injective s ∧ s (actualStockFrameOpenBall_zero F r hr)=p ∧
      HasMFDerivAt Iꜰ Iᴇ s (actualStockFrameOpenBall_zero F r hr) rawMarkedFrame ∧
      ∀(c:C)(x:actualStockFrameOpenBall F r),
        s (actualStockFrameOpenBall_rotate (actualStockTransverseRotation ℝ)
          (actualStockTransverseRotation_norm (Y:=ℝ)) r c x)=originalRotation.action (activeLift c) (s x) := by
  constructor
  · refine ⟨Sum.elim (fun _↦1) (fun _↦-(1:Circle)),?_⟩
    intro h
    have h' := congrArg (fun z:E↦z.2) h
    change (-(1:ℂ))*1=1 at h'
    norm_num at h'
  obtain ⟨r,hr,s,hS,hI,h0,hD,hE⟩ :=
    exists_actualOriginalMarkedStabilizerDisk_from_linearSlice originalRotation p B activeMark
      rawActiveMark_realizes_literal_monomial rawMarkedFrame rawMarkedFrame_injective rawMarkedFrame_intertwines
  refine ⟨r,hr,s,hS,hI,h0,hD,fun c x↦?_⟩
  have h := hE c x
  rwa [←rawActiveMark_realizes_literal_monomial] at h

#print axioms rawActiveMark_realizes_literal_monomial
#print axioms raw_actual_nonfixed_stock_stabilizer_disk
end CannasHarness.RawActualMarkedStabilizerDisk
