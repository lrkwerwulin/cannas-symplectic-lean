import CannasHarness.Chapter28ActualOpenDiffeomorphAmbient
import CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube
import CannasHarness.Chapter28ActualNativeLocalFormTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedAmbientSource
open CannasHarness.Chapter28ActualOpenDiffeomorphAmbient
open CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube
open CannasHarness.Chapter28ActualNativeLocalFormTransport

variable {D Y L E M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iʸ" => 𝓘(ℝ,Y)
local notation "IP" => (Iᴸ.prod Iʸ)
local notation "IM" => 𝓘(ℝ,E)
local notation "Z" => (L×Y)

/-- Genuine removal of the top-open subtype, with the actual atlas. -/
def actualNativeOpenTopDiffeomorph {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (A : Type) [TopologicalSpace A] [ChartedSpace H A]
    (IA : ModelWithCorners ℝ F H) : Diffeomorph IA IA (⊤ : Opens A) A ∞ := by
  let f : (⊤ : Opens A)→A := Subtype.val
  let g : A→(⊤ : Opens A) := fun x↦⟨x,mem_univ _⟩
  have hg : ContMDiff IA IA ∞ g := (ContMDiff.subtypeVal_comp_iff ⊤ g).mp contMDiff_id
  exact ⟨⟨f,g,fun _↦Subtype.ext rfl,fun _↦rfl⟩,contMDiff_subtype_val,hg⟩

/-- The same actual product with an open transverse factor enters
the original ambient product by an exact partial diffeomorphism. -/
def actualMarkedAmbientInclusion (U : Opens Y) (z : L×U) :
    PartialDiffeomorph IP IP (L×U) Z ∞ :=
  let T := actualNativeOpenTopDiffeomorph (L×U) IP
  actualOpenDiffeomorphAmbient (⊤ : Opens (L×U)) (actualMarkedProductCarrier (L:=L) U)
      (T.trans (actualMarkedProductCarrierDiffeomorph U)) ⟨z,mem_univ _⟩

theorem actualMarkedAmbientInclusion_fullSource (U : Opens Y) (z x : L×U) :
    x∈(actualMarkedAmbientInclusion (D:=D) U z).source :=
  mem_univ _

/-- Actual inclusion without changing the original subtype. -/
def actualMarkedAmbientSourceInclusion (U : Opens Y) : L×U→Z := fun x↦(x.1,x.2.val)

theorem actualMarkedAmbientInclusion_value (U : Opens Y) (z x : L×U) :
    actualMarkedAmbientInclusion (D:=D) U z x=actualMarkedAmbientSourceInclusion U x := by
  let T := actualNativeOpenTopDiffeomorph (L×U) IP
  exact actualOpenDiffeomorphAmbient_apply (⊤ : Opens (L×U)) (actualMarkedProductCarrier (L:=L) U)
    (T.trans (actualMarkedProductCarrierDiffeomorph U)) ⟨z,mem_univ _⟩ (T.symm x)

theorem actualMarkedAmbientSourceInclusion_smooth (U : Opens Y) :
    ContMDiff IP IP ∞ (actualMarkedAmbientSourceInclusion (L:=L) U) :=
  contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)

theorem actualMarkedAmbientSourceInclusion_jet (U : Opens Y) (x : L×U) :
    (mfderiv IP IP (actualMarkedAmbientSourceInclusion (L:=L) U) x : (D×Y)→L[ℝ](D×Y))=
      ContinuousLinearMap.id ℝ (D×Y) := by
  have hv : HasMFDerivAt Iʸ Iʸ (Subtype.val : U→Y) x.2 (ContinuousLinearMap.id ℝ Y) :=
    ((contMDiff_subtype_val (I:=Iʸ) (U:=U) (n:=∞)).mdifferentiableAt
      (by simp : (∞:ℕ∞ω)≠0)).hasMFDerivAt.congr_mfderiv (actualNativeOpenSubtype_mfderiv U x.2)
  have hF : HasMFDerivAt IP Iᴸ (Prod.fst:L×U→L) x (ContinuousLinearMap.fst ℝ D Y) :=
    hasMFDerivAt_fst (I:=Iᴸ) (I':=Iʸ) (x:=x)
  have hS : HasMFDerivAt IP Iʸ (Prod.snd:L×U→U) x (ContinuousLinearMap.snd ℝ D Y) :=
    hasMFDerivAt_snd (I:=Iᴸ) (I':=Iʸ) (x:=x)
  let E0 : (D×Y)→L[ℝ](D×Y) := (ContinuousLinearMap.fst ℝ D Y).prod
    ((ContinuousLinearMap.id ℝ Y).comp (ContinuousLinearMap.snd ℝ D Y))
  have h : (mfderiv IP IP (actualMarkedAmbientSourceInclusion (L:=L) U) x :
      (D×Y)→L[ℝ](D×Y))=E0 := (hF.prodMk (hv.comp x hS)).mfderiv
  exact h.trans (ContinuousLinearMap.ext fun _↦rfl)

/-- Given the true subtype source and its genuine ambient map, the
ambient realization has the SAME full native jet at all actual source
points. The assertion says nothing about the arbitrary off-chart values. -/
theorem actualMarkedAmbientSource_transport_jet (U : Opens Y)
    (F : PartialDiffeomorph IP IM (L×U) M ∞)
    (F0 : PartialDiffeomorph IP IM Z M ∞)
    (hC : ∀ x : L×U,F0 (actualMarkedAmbientSourceInclusion U x)=F x)
    (x : L×U) (hx : actualMarkedAmbientSourceInclusion U x∈F0.source) :
    (mfderiv IP IM (F0 : Z→M) (actualMarkedAmbientSourceInclusion U x) : (D×Y)→L[ℝ]E)=
      (mfderiv IP IM (F : L×U→M) x : (D×Y)→L[ℝ]E) := by
  let j := actualMarkedAmbientSourceInclusion (L:=L) U
  let d : (D×Y)→L[ℝ]E := mfderiv IP IM (F0:Z→M) (j x)
  let p : (D×Y)→L[ℝ](D×Y) := mfderiv IP IP j x
  have he : (F0:Z→M)∘j=(F:L×U→M) := funext hC
  have hj := (actualMarkedAmbientSourceInclusion_smooth (D:=D) (L:=L) U).mdifferentiableAt
    (x:=x) (by simp)
  have hc : (mfderiv IP IM ((F0:Z→M)∘j) x : (D×Y)→L[ℝ]E)=d.comp p :=
    mfderiv_comp x (F0.mdifferentiableAt (by simp) hx) hj
  have hp : p=ContinuousLinearMap.id ℝ (D×Y) := actualMarkedAmbientSourceInclusion_jet (D:=D) U x
  rw [he] at hc
  exact (hc.trans ((congrArg (fun T : (D×Y)→L[ℝ](D×Y)↦d.comp T) hp).trans
    (ContinuousLinearMap.comp_id d))).symm

/-- Genuine ambient original tube with the literal inverse and actual
forward values on the original chart. -/
def actualMarkedAmbientTube (U : Opens Y) (z : L×U)
    (F : PartialDiffeomorph IP IM (L×U) M ∞) : PartialDiffeomorph IP IM Z M ∞ :=
  (actualMarkedAmbientInclusion (D:=D) U z).symm.trans F

theorem actualMarkedAmbientTube_value (U : Opens Y) (z x : L×U)
    (F : PartialDiffeomorph IP IM (L×U) M ∞) :
    actualMarkedAmbientTube U z F (actualMarkedAmbientSourceInclusion U x)=F x := by
  rw [←actualMarkedAmbientInclusion_value (D:=D) U z x]
  let j := actualMarkedAmbientInclusion (D:=D) U z
  change F (j.symm (j x))=F x
  exact congrArg (F : L×U→M) (j.left_inv (actualMarkedAmbientInclusion_fullSource (D:=D) U z x))

theorem actualMarkedAmbientTube_source_of (U : Opens Y) (z x : L×U)
    (F : PartialDiffeomorph IP IM (L×U) M ∞) (hx : x∈F.source) :
    actualMarkedAmbientSourceInclusion U x∈(actualMarkedAmbientTube U z F).source := by
  rw [←actualMarkedAmbientInclusion_value (D:=D) U z x]
  let j := actualMarkedAmbientInclusion (D:=D) U z
  have h₁ := actualMarkedAmbientInclusion_fullSource (D:=D) U z x
  refine ⟨j.map_source h₁,?_⟩
  change j.symm (j x)∈F.source
  exact (congrArg (fun t : L×U↦t∈F.source) (j.left_inv h₁)).mpr hx

/-- Literal tangent preservation in the finally constructed ambient
source, not conditioned on a separately proposed ambient chart. -/
theorem actualMarkedAmbientTube_jet (U : Opens Y) (z x : L×U)
    (F : PartialDiffeomorph IP IM (L×U) M ∞) (hx : x∈F.source) :
    (mfderiv IP IM (actualMarkedAmbientTube U z F) (actualMarkedAmbientSourceInclusion U x) :
      (D×Y)→L[ℝ]E)=(mfderiv IP IM F x : (D×Y)→L[ℝ]E) :=
  actualMarkedAmbientSource_transport_jet U F (actualMarkedAmbientTube U z F)
    (fun y↦actualMarkedAmbientTube_value U z y F) x (actualMarkedAmbientTube_source_of U z x F hx)

end CannasHarness.Chapter28ActualMarkedAmbientSource
