import CannasHarness.Chapter28ActualMarkedAnnihilatorCoordinates
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedFreeMomentumShift
open CannasHarness.Chapter28ActualMarkedAnnihilatorCoordinates

variable {I J D W : Type} [Fintype J] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (R : Basis (I⊕J) ℝ D) (K : Submodule ℝ D) (hK : K=actualMarkedLeftPeriodSpan R)
  (P : D→L[ℝ] K) (A : K→W→L[ℝ]W) (B : W→L[ℝ]W→L[ℝ]ℝ) (x₀ : D→L[ℝ]ℝ)
-- Expose the already canonical operator norm to elaboration on
-- the continuous covector space and its subtype. No replacement norm.
local instance markedCovectorNormGroup : NormedAddCommGroup (D→L[ℝ]ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance markedCovectorNormSpace : NormedSpace ℝ (D→L[ℝ]ℝ) :=
  ContinuousLinearMap.toNormedSpace

local notation "Λ" => actualMarkedContinuousAnnihilator K
local notation "X" => (J→ℝ)
local notation "L" => actualMarkedAnnihilatorCoordinates R K hK
local notation "v" => (fun j : J↦R (Sum.inr j))

/-- Actual signed 1/2 native quadratic correction evaluated on the
literal fixed complement, including the same original moment offset.
It is not silently discarded by assuming the kernel projection kills
the newly marked lattice complement. -/
def actualMarkedFreeQuadratic (w : W) (j : J) : ℝ :=
  x₀ (v j)+(1/2 : ℝ)*B (A (P (v j)) w) w

local notation "Q" => actualMarkedFreeQuadratic R K P A B x₀

omit [FiniteDimensional ℝ D] in
theorem actualMarkedFreeQuadratic_contDiff : ContDiff ℝ ∞ Q := by
  apply contDiff_pi.mpr
  intro j
  have h : ContDiff ℝ ∞ (fun w : W↦B (A (P (v j)) w) w) :=
    (B.contDiff.comp (A (P (v j))).contDiff).clm_apply contDiff_id
  exact contDiff_const.add (contDiff_const.mul h)

/-- True affine-in-annihilator and quadratic-in-slice transformation
using the original normed manifold carriers. The exact inverse
subtracts the same native coefficient; it is not a new chart witness. -/
def actualMarkedFreeMomentumShift :
    Diffeomorph 𝓘(ℝ,Λ×W) 𝓘(ℝ,X×W) (Λ×W) (X×W) ∞ := by
  let f : (Λ×W)→X×W := fun p↦(L p.1+Q p.2,p.2)
  let g : (X×W)→Λ×W := fun p↦((L).symm (p.1-Q p.2),p.2)
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro p
    change ((L).symm (L p.1+Q p.2-Q p.2),p.2)=p
    simp
  · intro p
    change (L ((L).symm (p.1-Q p.2))+Q p.2,p.2)=p
    simp
  · have h₁ : ContDiff ℝ ∞ (fun p : Λ×W↦L p.1) := by
      apply contDiff_pi.mpr
      intro j
      let e : Λ→L[ℝ]ℝ := (ContinuousLinearMap.apply ℝ ℝ (v j)).comp
        ((actualMarkedContinuousAnnihilator K).subtypeL)
      change ContDiff ℝ ∞ (fun p : Λ×W↦e p.1)
      have he : ContDiff ℝ ∞ (fun a : Λ↦e a) :=
        ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Λ) (F:=ℝ) (n:=∞) e
      exact he.comp contDiff_fst
    have h₂ : ContDiff ℝ ∞ (fun p : Λ×W↦Q p.2) :=
      (actualMarkedFreeQuadratic_contDiff R K P A B x₀).comp contDiff_snd
    have hF : ContDiff ℝ ∞ f := (h₁.add h₂).prodMk contDiff_snd
    exact hF.contMDiff
  · classical
    let e : J→Λ := fun j↦(L).symm (Pi.single j 1)
    have hWrite (a : X) : (L).symm a=∑j : J,a j•e j := by
      have hv : (∑j : J,a j•Pi.single j (1:ℝ))=a := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
      calc
        (L).symm a=(L).symm (∑j : J,a j•Pi.single j (1:ℝ)) := congrArg (L).symm hv.symm
        _=∑j : J,a j•e j := by simp [e,map_sum]
    let h : (X×W)→X := fun p↦p.1-Q p.2
    have h₁ : ContDiff ℝ ∞ h :=
      contDiff_fst.sub ((actualMarkedFreeQuadratic_contDiff R K P A B x₀).comp contDiff_snd)
    have h₂ : ContDiff ℝ ∞ (fun p : X×W↦(L).symm (h p)) := by
      have he : (fun p : X×W↦(L).symm (h p))=fun p↦∑j : J,(h p) j•e j := funext (fun p↦hWrite (h p))
      rw [he]
      exact ContDiff.sum (fun j _↦((contDiff_apply ℝ ℝ j).comp h₁).smul contDiff_const)
    have hG : ContDiff ℝ ∞ g := h₂.prodMk contDiff_snd
    exact hG.contMDiff

local notation "E" => actualMarkedFreeMomentumShift R K hK P A B x₀

/-- The actual free period moment of the original literal sum, with
exact sign and half coefficient, now equals the new real coordinate. -/
theorem actualMarkedFreeMomentumShift_moment (z : Λ×W) (j : J) :
    (E z).1 j=x₀ (v j)+z.1.val (v j)+(1/2 : ℝ)*B (A (P (v j)) z.2) z.2 := by
  change z.1.val (v j)+(x₀ (v j)+(1/2 : ℝ)*B (A (P (v j)) z.2) z.2)=_
  ring

omit [Fintype J] [FiniteDimensional ℝ D] [NormedAddCommGroup W] [NormedSpace ℝ W] in
include hK in
/-- The active period evaluations of the literal continuous
annihilator vanish BEFORE any symplectic comparison is assumed. -/
theorem actualMarkedFreeMomentumShift_ann_active (z : Λ×W) (i : I) :
    z.1.val (R (Sum.inl i))=0 := by
  have hi : R (Sum.inl i)∈K := by
    rw [hK]
    exact Submodule.subset_span ⟨i,rfl⟩
  exact z.1.property ⟨R (Sum.inl i),hi⟩

end CannasHarness.Chapter28ActualMarkedFreeMomentumShift
