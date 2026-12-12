import CannasHarness.Chapter28ActualNativeMarkedFlowPlateau
import CannasHarness.Chapter28ActualMarkedInvariantMoserField
import CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedOriginalMoserFlow
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27NativeCompactFlow
open CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff
open CannasHarness.Chapter28ActualNativeMarkedCompactFlow
open CannasHarness.Chapter28ActualNativeMarkedFlowPlateau
open CannasHarness.Chapter28ActualMarkedUniformAffinePencil
open CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph
open CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive
open CannasHarness.Chapter28ActualMarkedInvariantMoserField

variable {D Y L H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [Group H]
variable (A : Opens Y) (R : H→* (Y≃L[ℝ]Y))
variable (hAInv : ∀ g : H, MapsTo (R g) A A)
local notation "EF" => (D×Y)
local notation "M" => (L×A)
local notation "IE" => 𝓘(ℝ,EF)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ((IE).prod (IR))
local notation "IT" => 𝓘(ℝ,EF×ℝ)
local notation "Alt" => (EF[⋀^Fin 2]→L[ℝ]ℝ)
local instance baseChart : ChartedSpace EF M := prodChartedSpace D L Y A
local instance baseSmooth : IsManifold IE ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,D)) (I':=𝓘(ℝ,Y)) (n:=∞) L A

include hAInv in
theorem actualMarkedRho_symm_mapsTo (g : H) : MapsTo (R g).symm A A := by
  have e : (R g).symm=R g⁻¹ := (map_inv R g).symm
  rw [e]
  exact hAInv g⁻¹

/-- Actual inherited marked original product action element, not
a standalone diffeomorphism hypothesis on the local model. -/
def actualMarkedRhoDiffeomorph (z : A) (l : L) (g : H) : M ≃ₘ⟮IE,IE⟯ M :=
  actualMarkedOpenLinearDiffeomorph (D:=D) A z l (R g) (hAInv g) (actualMarkedRho_symm_mapsTo A R hAInv g)

theorem actualMarkedRhoDiffeomorph_apply (z : A) (l : L) (g : H) (p : M) :
    actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g p=
      (l*p.1,⟨R g p.2.val,hAInv g p.2.property⟩) := rfl

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ Y]
  [CompactSpace L] [T2Space L] [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
local instance clockChart : ChartedSpace (EF×ℝ) (M×ℝ) := prodChartedSpace EF M ℝ ℝ
local instance clockSmooth : IsManifold IT ∞ (M×ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IE) (I':=IR) (n:=∞) M ℝ

/-- Actual local equivariant Moser flow through the *whole* original
compact marked orbit on one invariant open initial-point domain:
all original times [0,1] are contained in the exact displayed
open interval, all trajectories there stay in the regular locus
and solve the original uncut signed native equation. No assumed
flow, preserved norm, common width, or supplied primitive. -/
theorem exists_actualMarkedOriginalMoserLocalFlow
    (hR : Continuous (fun g : H↦(R g).toContinuousLinearMap))
    (hA : Convex ℝ (A:Set Y)) (z : A) (hz : z.val=0)
    (ω₀ ω₁ : SymplecticForm EF M)
    (hMatch : ∀ l : L,ω₁.form (l,z)=ω₀.form (l,z))
    (hInv₀ : ∀ (l : L)(g : H), Form.pullback (E:=EF) (F:=EF)
      (actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g) ω₀.form=ω₀.form)
    (hInv₁ : ∀ (l : L)(g : H), Form.pullback (E:=EF) (F:=EF)
      (actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g) ω₁.form=ω₁.form) :
    let α := actualMarkedRelativePrimitive A z (ω₁.form-ω₀.form)
    let X := actualNativeSignedPencilField ω₀.form ω₁.form α
    let J := Ioo (-1/8:ℝ) (9/8)
    ∃ V : Opens M,∃ Φ : M×ℝ→M,
      (∀ l : L,(l,z)∈V) ∧ ContMDiff IP IE ∞ Φ ∧ (∀ p : M,Φ (p,0)=p) ∧
      (∀ (l : L)(s : ℝ),s∈J → Φ ((l,z),s)=(l,z)) ∧
      (∀ (l : L)(g : H)(p : M),
        actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g p∈V ↔ p∈V) ∧
      (∀ (l : L)(g : H)(p : M)(s : ℝ),
        Φ (actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g p,s)=
          actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g (Φ (p,s))) ∧
      (∀ (p : M),p∈V → ∀ s∈J,
        actualNativeLeftNondegenerate (show Alt from actualNativeCouplingAffine ω₀.form ω₁.form s (Φ (p,s))) ∧
        HasMFDerivAt IR IE (fun t : ℝ↦Φ (p,t)) s ((1:ℝ→L[ℝ]ℝ).smulRight (X s (Φ (p,s))))) ∧
      (∀ s∈J,InjOn (fun p : M↦Φ (p,s)) V) := by
  dsimp only
  let α := actualMarkedRelativePrimitive A z (ω₁.form-ω₀.form)
  let X : ℝ→M→EF := fun s p↦actualNativeSignedPencilField ω₀.form ω₁.form α s p
  let J := Ioo (-1/8:ℝ) (9/8)
  let K := Icc (-1/8:ℝ) (9/8)
  let T := Ioo (-1/4:ℝ) (5/4)
  let U : Set (M×ℝ) := {q | actualNativeLeftNondegenerate
    (show Alt from actualNativeCouplingAffine ω₀.form ω₁.form q.2 q.1)}
  have hU : IsOpen U :=
    (actual_native_affine_pencil_nondegenerate_isOpen ω₀.form ω₁.form ω₀.isSymplectic.1 ω₁.isSymplectic.1).preimage
      (continuous_snd.prodMk continuous_fst)
  have hd := actualMarkedSignedMoserData A hA z hz ω₀ ω₁ hMatch
  have hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U :=
    hd.2.2.2.2.1.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn (fun _ h↦h)
  obtain ⟨S,hS,hzS,hND⟩ := exists_actualMarkedUniformAffinePencilWindow A z ω₀.form ω₁.form
    ω₀.isSymplectic.1 ω₁.isSymplectic.1 hMatch (fun l↦ω₀.isSymplectic.2.2 (l,z))
  obtain ⟨b,O,hO,h0O,_hOS,hOInv,hbInv,hc,hK,hcIn,hOne⟩ :=
    exists_actualMarkedCompactSpacetimeCutoff (D:=D) (L:=L) R hR A z hz S hS hzS
  let v : M×ℝ→ℝ := fun q↦b q.1.2.val*actualMarkedClockBump q.2
  have hvU : tsupport v⊆U := by
    intro q hq
    exact hND q.2 ⟨(hcIn hq).2.1.le,(hcIn hq).2.2.le⟩ q.1.1 q.1.2 (hcIn hq).1
  obtain ⟨F,hF⟩ := exists_actualNativeMarkedCompactFlow X U hU hX v hc hvU hK
  let Ψ : M×ℝ→M×ℝ := fun q↦F.eval ((q.1,0),q.2)
  let Φ : M×ℝ→M := fun q↦(Ψ q).1
  let P : Set (M×ℝ) := {q | q.1.2.val∈O ∧ q.2∈T}
  have hP : IsOpen P :=
    (hO.preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).inter
      (isOpen_Ioo.preimage continuous_snd)
  let V : Set M := {p | ∀ s∈K,Ψ (p,s)∈P}
  have hΨ : ContMDiff IP IT ∞ Ψ :=
    hF.comp (by
      have hm : ContMDiff IP IP ∞ (fun q : M×ℝ↦(q.1,(0:ℝ))) := contMDiff_fst.prodMk contMDiff_const
      have hm' : ContMDiff IP IT ∞ (fun q : M×ℝ↦(q.1,(0:ℝ))) := by
        rw [modelWithCornersSelf_prod]
        exact hm
      exact hm'.prodMk contMDiff_snd)
  have hΦ : ContMDiff IP IE ∞ Φ := by
    have hp : ContMDiff IT IE ∞ (Prod.fst : M×ℝ→M) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst
    exact hp.comp hΨ
  have hV : IsOpen V := isOpen_actualNativeMarkedFlowCommonDomain Ψ hΨ.continuous P hP K isCompact_Icc
  have hZeroT (l : L) (t : ℝ) (ht : t∈T) : Ψ ((l,z),t)=((l,z),t) := by
    have hf := actualNativeMarkedCompactFlow_fixed_clock_line X U hU hX v hc hvU F
      (l,z) 0 (-1/4) (5/4) ⟨by norm_num,by norm_num⟩
      (fun s _↦hd.2.2.2.1 (0+s) l)
      (fun s hs↦hOne ((l,z),0+s) (hz ▸ h0O) (by simpa only [zero_add] using Ioo_subset_Icc_self hs))
      t ht
    simpa only [Ψ,zero_add] using hf
  have hKT : K⊆T := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hJ (t : ℝ) (ht : t∈J) : t∈K := Ioo_subset_Icc_self ht
  have hZeroAll (l : L) : (l,z)∈V := by
    intro s hs
    have ht := hKT hs
    change Ψ ((l,z),s)∈P
    rw [hZeroT l s ht]
    exact ⟨hz ▸ h0O,ht⟩
  have hEqu (l : L) (g : H) (p : M) (s : ℝ) :
      let f := actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g
      Ψ (f p,s)= (f (Ψ (p,s)).1,(Ψ (p,s)).2) := by
    dsimp only
    let f := actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g
    have hbEq (q : M×ℝ) : v (f q.1,q.2)=v q := by
      change b (R g q.1.2.val) * actualMarkedClockBump q.2=
        b q.1.2.val * actualMarkedClockBump q.2
      rw [hbInv]
    have hxEq (q : M×ℝ) (hq : q∈U) : X q.2 (f q.1)=
        (show EF→L[ℝ]EF from mfderiv IE IE f q.1) (X q.2 q.1) :=
      actualMarkedSignedMoserField_covariant A hA z hz ω₀ ω₁ l (R g) (hAInv g)
        (actualMarkedRho_symm_mapsTo A R hAInv g) (hInv₀ l g) (hInv₁ l g) q.2 q.1 hq
    exact actualNativeMarkedCompactFlow_covariant X U hU hX v hc hvU F f f.contMDiff hbEq hxEq (p,0) s
  have hB (p : M) (hp : p∈V) (t : ℝ) (ht : t∈J) : v (Ψ (p,t))=1 := by
    have hq : Ψ (p,t)∈P := hp t (hJ t ht)
    exact hOne _ hq.1 (Ioo_subset_Icc_self hq.2)
  have hTrack (p : M) (hp : p∈V) (s : ℝ) (hs : s∈J) :=
    actualNativeMarkedCompactFlow_onPlateau X U hU hX v hc hvU F p 0 (-1/8) (9/8)
      ⟨by norm_num,by norm_num⟩ (hB p hp) s hs
  refine ⟨⟨V,hV⟩,Φ,hZeroAll,hΦ,?_,?_,?_,?_,?_,?_⟩
  · intro p
    exact congrArg Prod.fst (F.zero (p,0))
  · intro l s hs
    exact congrArg Prod.fst (hZeroT l s (hKT (hJ s hs)))
  · intro l g p
    let f := actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g
    apply actualNativeMarkedFlowCommonDomain_covariant Ψ f (fun q↦(f q.1,q.2)) P K
      (hEqu l g) _ p
    intro q
    change (R g q.1.2.val∈O ∧ q.2∈T) ↔ (q.1.2.val∈O ∧ q.2∈T)
    rw [hOInv]
  · intro l g p s
    exact congrArg Prod.fst (hEqu l g p s)
  · intro p hp s hs
    have hh := hTrack p hp s hs
    have hpU : Ψ (p,s)∈U := hh.2.1
    have htime : (Ψ (p,s)).2=s := by simpa only [zero_add] using hh.1
    refine ⟨?_,by simpa only [Φ,Ψ,zero_add] using hh.2.2⟩
    change actualNativeLeftNondegenerate
      (show Alt from actualNativeCouplingAffine ω₀.form ω₁.form (Ψ (p,s)).2 (Φ (p,s))) at hpU
    rw [htime] at hpU
    exact hpU
  · intro s hs p hp q hq hEq
    have hp' := (hTrack p hp s hs).1
    have hq' := (hTrack q hq s hs).1
    have hTotal : F.eval ((p,0),s)=F.eval ((q,0),s) := Prod.ext hEq (hp'.trans hq'.symm)
    have e : (p,(0:ℝ))=(q,(0:ℝ)) := (F.timeHomeomorph s).injective hTotal
    exact congrArg Prod.fst e

end CannasHarness.Chapter28ActualMarkedOriginalMoserFlow
