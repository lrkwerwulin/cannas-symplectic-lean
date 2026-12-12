import CannasHarness.Chapter28ActualClosedConvexIntervalAverage
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval BigOperators
namespace CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualClosedConvexIntervalAverage
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "I" => Icc (0:ℝ) 1

local instance radialOperatorNormedGroup : NormedAddCommGroup (E→L[ℝ]A₁) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance radialOperatorNormedSpace : NormedSpace ℝ (E→L[ℝ]A₁) :=
  ContinuousLinearMap.toNormedSpace

def actualRadialAltEval {n : ℕ} (w : Fin n→E) : (E [⋀^Fin n]→L[ℝ] ℝ)→L[ℝ]ℝ where
  toFun B := B w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const w

@[simp] theorem actualRadialAltEval_apply {n : ℕ} (w : Fin n→E) (B : E [⋀^Fin n]→L[ℝ] ℝ) :
    actualRadialAltEval w B=B w := rfl

theorem actualRadialAlternatize_one_eval (A : E→L[ℝ]A₁) (u v : E) :
    alternatizeUncurryFin A ![u,v]=A u ![v]-A v ![u] := by
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h₀ : (0:Fin 2).removeNth ![u,v]=![v] := by funext i;fin_cases i;rfl
  have h₁ : (1:Fin 2).removeNth ![u,v]=![u] := by funext i;fin_cases i;rfl
  norm_num [h₀,h₁,sub_eq_add_neg]

theorem actualRadialAlternatize_two_eval (A : E→L[ℝ]A₂) (r u v : E) :
    alternatizeUncurryFin A ![r,u,v]=A r ![u,v]-A u ![r,v]+A v ![r,u] := by
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_three]
  have h₀ : (0:Fin 3).removeNth ![r,u,v]=![u,v] := by funext i;fin_cases i<;>rfl
  have h₁ : (1:Fin 3).removeNth ![r,u,v]=![r,v] := by funext i;fin_cases i<;>rfl
  have h₂ : (2:Fin 3).removeNth ![r,u,v]=![r,u] := by funext i;fin_cases i<;>rfl
  norm_num [h₀,h₁,h₂,sub_eq_add_neg]
  rfl

theorem actualRadialTwoForm_swap (B : A₂) (u v : E) : B ![v,u]=-B ![u,v] := by
  have h := B.toAlternatingMap.map_swap ![u,v] (show (0:Fin 2)≠1 from Fin.zero_ne_one)
  have he : (![u,v] : Fin 2→E) ∘ Equiv.swap 0 1 = ![v,u] := by
    funext i
    fin_cases i <;> simp
  rw [he] at h
  exact h

/-- The actual straight homotopy from c to x. -/
def actualConvexRadialPoint (c : E) (p : E×ℝ) : E := c+p.2•(p.1-c)

theorem actualConvexRadialPoint_mem (D : Set E) (hD : Convex ℝ D) (c x : E)
    (hc : c∈D) (hx : x∈D) (t : ℝ) (ht : t∈I) :
    actualConvexRadialPoint c (x,t)∈D :=
  hD.add_smul_sub_mem hc hx ht

theorem actualConvexRadialPoint_contDiff (c : E) : ContDiff ℝ ∞ (actualConvexRadialPoint c) :=
  contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))

theorem actualConvexRadialPoint_hasFDerivAt_x (c x : E) (t : ℝ) :
    HasFDerivAt (fun y↦actualConvexRadialPoint c (y,t)) (t•ContinuousLinearMap.id ℝ E) x :=
  ((((ContinuousLinearMap.id ℝ E).hasFDerivAt).sub_const c).const_smul t).const_add c

theorem actualConvexRadialPoint_hasDerivAt_t (c x : E) (t : ℝ) :
    HasDerivAt (fun s↦actualConvexRadialPoint c (x,s)) (x-c) t := by
  have h := ((hasDerivAt_id t).smul_const (x-c)).const_add c
  change HasDerivAt (fun s : ℝ↦c+s•(x-c)) (x-c) t
  simpa only [id_eq,one_smul] using h

/-- The literal radial integral integrand for a degree-two form,
including its degree-dependent factor t. -/
def actualConvexRadialTwoFormIntegrand (β : E→A₂) (c : E) (p : E×ℝ) : A₁ :=
  p.2 • (curryLeft (β (actualConvexRadialPoint c p)) (p.1-c))

def actualConvexRadialOneForm (β : E→A₂) (c x : E) : A₁ :=
  ∫t : ℝ in 0..1,actualConvexRadialTwoFormIntegrand β c (x,t)

theorem actualConvexRadialTwoFormIntegrand_smooth
    (D : Set E) (hCv : Convex ℝ D) (β : E→A₂) (hβ : ContDiffOn ℝ ∞ β D)
    (c : E) (hc : c∈D) :
    ContDiffOn ℝ ∞ (actualConvexRadialTwoFormIntegrand β c) (D×ˢI) := by
  have hM : MapsTo (actualConvexRadialPoint c) (D×ˢI) D :=
    fun p hp↦actualConvexRadialPoint_mem D hCv c p.1 hc hp.1 p.2 hp.2
  have hR := hβ.comp (actualConvexRadialPoint_contDiff c).contDiffOn hM
  let C : A₂→L[ℝ](E→L[ℝ]A₁) := (curryLeftLI (n:=1) (𝕜:=ℝ) (E:=E) (F:=ℝ)).toContinuousLinearMap
  have hx : ContDiff ℝ ∞ (fun p : E×ℝ↦p.1-c) := contDiff_fst.sub contDiff_const
  have hC := (C.contDiff.comp_contDiffOn hR).clm_apply hx.contDiffOn
  exact contDiff_snd.contDiffOn.smul hC

theorem actualConvexRadialOneForm_smooth
    (D : Set E) (hClosed : IsClosed D) (hCv : Convex ℝ D) (hInt : (interior D).Nonempty)
    (β : E→A₂) (hβ : ContDiffOn ℝ ∞ β D) (c : E) (hc : c∈D) :
    ContDiffOn ℝ ∞ (actualConvexRadialOneForm β c) D :=
  actualClosedConvexAverage_contDiffOn D hClosed hCv hInt (actualConvexRadialTwoFormIntegrand β c)
    (actualConvexRadialTwoFormIntegrand_smooth D hCv β hβ c hc)

/-- The jointly computed partial derivative agrees with the derivative
within D at every actual parameter value, including collapsed walls. -/
theorem actualRadialSpatialDerivative_hasFDerivWithinAt
    (F : E×ℝ→A₁) (D : Set E) (hF : DifferentiableOn ℝ F (D×ˢI))
    (x : E) (hx : x∈D) (t : ℝ) (ht : t∈I) :
    HasFDerivWithinAt (fun y↦F (y,t)) (actualRelativeSpatialDerivative F D (x,t)) D x := by
  have hj : HasFDerivAt (fun y : E↦(y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).congr_fderiv (by ext z <;> rfl)
  have hM : MapsTo (fun y : E↦(y,t)) D (D×ˢI) := fun _ hy↦⟨hy,ht⟩
  exact (hF (x,t) ⟨hx,ht⟩).hasFDerivWithinAt.comp x hj.hasFDerivWithinAt hM

theorem actualConvexRadialSpatial_eval (D : Set E) (hCv : Convex ℝ D)
    (hD : UniqueDiffOn ℝ D) (β : E→A₂) (hβ : ContDiffOn ℝ ∞ β D)
    (c x : E) (hc : c∈D) (hx : x∈D) (t : ℝ) (ht : t∈I) (u v : E) :
    let y := actualConvexRadialPoint c (x,t)
    actualRelativeSpatialDerivative (actualConvexRadialTwoFormIntegrand β c) D (x,t) u ![v] =
      t * (t * fderivWithin ℝ β D y u ![x-c,v] + β y ![u,v]) := by
  dsimp only
  let y := actualConvexRadialPoint c (x,t)
  let C : A₂→L[ℝ](E→L[ℝ]A₁) := (curryLeftLI (n:=1) (𝕜:=ℝ) (E:=E) (F:=ℝ)).toContinuousLinearMap
  have hy := actualConvexRadialPoint_mem D hCv c x hc hx t ht
  have hG := actualConvexRadialTwoFormIntegrand_smooth D hCv β hβ c hc
  have hQ := actualRadialSpatialDerivative_hasFDerivWithinAt (actualConvexRadialTwoFormIntegrand β c)
    D (hG.differentiableOn (by simp)) x hx t ht
  have hρ := (actualConvexRadialPoint_hasFDerivAt_x c x t).hasFDerivWithinAt (s:=D)
  have hMap : MapsTo (fun z↦actualConvexRadialPoint c (z,t)) D D :=
    fun z hz↦actualConvexRadialPoint_mem D hCv c z hc hz t ht
  have hB := ((hβ y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp x hρ hMap
  have hCC : HasFDerivAt (fun w : A₂↦C w) C (β y) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=A₂) (F:=E→L[ℝ]A₁) C
  have hC := hCC.comp_hasFDerivWithinAt x hB
  have hX := (((ContinuousLinearMap.id ℝ E).hasFDerivAt (x:=x)).sub_const c).hasFDerivWithinAt (s:=D)
  have hH := (hC.clm_apply hX).const_smul t
  have hf := congrArg (fun L : E→L[ℝ]A₁↦L u ![v])
    ((hQ.fderivWithin (hD x hx)).symm.trans (hH.fderivWithin (hD x hx)))
  simp [smul_eq_mul] at hf
  have hCe (A : A₂) (r : E) : C A r ![v]=A ![r,v] := rfl
  have hS : fderivWithin ℝ β D y u ![x-c,v] =
      fderivWithin ℝ β D y u ![x,v]-fderivWithin ℝ β D y u ![c,v] :=
    (fderivWithin ℝ β D y u).map_vecCons_sub x c ![v]
  exact hf.trans (by
    rw [hCe,hCe,hCe]
    change t*β y ![u,v]+t*(t*(fderivWithin ℝ β D y u ![x,v]-fderivWithin ℝ β D y u ![c,v])) =
      t*(t*fderivWithin ℝ β D y u ![x-c,v]+β y ![u,v])
    rw [hS]
    ring)
end CannasHarness.Chapter28ActualConvexRadialTwoFormData
