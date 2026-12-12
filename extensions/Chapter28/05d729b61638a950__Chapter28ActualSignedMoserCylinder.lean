import CannasHarness.Chapter06CylinderCartanScoped

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualSignedMoserCylinder

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => (ℝ×E)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)
local notation "B₁" => (P [⋀^Fin 1]→L[ℝ]ℝ)
local notation "B₂" => (P [⋀^Fin 2]→L[ℝ]ℝ)
local notation "ι" => ContinuousLinearMap.inr ℝ ℝ E
local notation "π" => ContinuousLinearMap.snd ℝ ℝ E
local notation "τ" => ContinuousLinearMap.fst ℝ ℝ E

/-- True positive dt wedge the given spatial covector, as a
continuous linear operation on alternating coefficients. -/
def actualTimeWedge : A₁→L[ℝ]B₂ :=
  (alternatizeUncurryFinCLM ℝ P ℝ).comp
    ((ContinuousLinearMap.smulRightL ℝ P B₁ τ).comp (compContinuousLinearMapCLM π))

/-- Literal Ω_t+dt∧α, with the sign for i_XΩ_t=-α. -/
def actualSignedCylinder (W:P→A₂) (α:E→A₁) (z:P) : B₂ :=
  (W z).compContinuousLinearMap π+actualTimeWedge (α z.2)

private theorem twoInputs {X:Type*} (v:Fin 2→X) :
    v=Fin.cons (v 0) (fun _↦v 1) := by
  funext i
  fin_cases i <;> rfl

private theorem oneInput {X:Type*} (v:Fin 1→X) : (fun _:Fin 1↦v 0)=v :=
  funext (fun i↦congrArg v (Subsingleton.elim 0 i))

/-- Actual signed time-wedge and tangent evaluation in the common
finite-dimensional form conventions, with no factor of two. -/
theorem actualSignedCylinder_eval (W:P→A₂) (α:E→A₁) (z u v:P) :
    actualSignedCylinder W α z (Fin.cons u (fun _↦v)) =
      W z (Fin.cons u.2 (fun _↦v.2))+
        (u.1*α z.2 (fun _↦v.2)-v.1*α z.2 (fun _↦u.2)) := by
  change W z (π ∘ Fin.cons u (fun _↦v))+
    alternatizeUncurryFin ((τ).smulRight ((α z.2).compContinuousLinearMap π))
      (Fin.cons u (fun _↦v)) = _
  have hπ : π ∘ Fin.cons u (fun _:Fin 1↦v)=Fin.cons u.2 (fun _:Fin 1↦v.2) := by
    funext i
    fin_cases i <;> rfl
  rw [hπ,alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h₁ : @Fin.removeNth 1 (fun _↦P) (1:Fin 2) (Fin.cons u (fun _:Fin 1↦v))=(fun _:Fin 1↦u) := by
    funext i
    fin_cases i
    rfl
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,Fin.cons_zero,Fin.cons_one,
    Fin.removeNth_zero,Fin.tail_cons,h₁,one_smul,neg_one_smul,ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,smul_eq_mul]
  rfl

open CannasHarness.Smooth.Ch06CylinderCalculus

/-- True horizontal restriction of the constructed form. -/
theorem actualSignedCylinder_horizontal (W:P→A₂) (α:E→A₁) (t:ℝ) (x:E) :
    cylinderHorizontal (actualSignedCylinder W α) t x=W (t,x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change actualSignedCylinder W α (t,x) (ι ∘ v)=W (t,x) v
  rw [twoInputs v]
  have harg : ι ∘ Fin.cons (v 0) (fun _:Fin 1↦v 1)=Fin.cons (0,v 0) (fun _:Fin 1↦(0,v 1)) := by
    funext i
    fin_cases i <;> rfl
  rw [harg]
  rw [actualSignedCylinder_eval]
  simp only [zero_mul,sub_self,add_zero]

/-- True mixed time-first restriction is precisely the spatial one-form. -/
theorem actualSignedCylinder_vertical (W:P→A₂) (α:E→A₁) (t:ℝ) (x:E) :
    cylinderVertical (actualSignedCylinder W α) t x=α x := by
  apply ContinuousAlternatingMap.ext
  intro v
  change actualSignedCylinder W α (t,x) (Fin.cons ((1:ℝ),(0:E)) (ι ∘ v))=α x v
  rw [←oneInput v]
  change actualSignedCylinder W α (t,x) (Fin.cons ((1:ℝ),(0:E)) (fun _↦(0,v 0)))=_
  rw [actualSignedCylinder_eval]
  simp only [one_mul,zero_mul,sub_zero]
  have h : W (t,x) (Fin.cons 0 (fun _↦v 0))=0 := by
    refine (W (t,x)).map_coord_zero (i:=0) ?_
    rfl
  rw [h,zero_add]

/-- Joint true differentiability of the cylinder coefficients. -/
theorem actualSignedCylinder_differentiableAt (W:P→A₂) (α:E→A₁) (t:ℝ) (x:E)
    (hW:DifferentiableAt ℝ W (t,x)) (hα:DifferentiableAt ℝ α x) :
    DifferentiableAt ℝ (actualSignedCylinder W α) (t,x) := by
  let T : A₂→L[ℝ]B₂ := compContinuousLinearMapCLM π
  have hLift : DifferentiableAt ℝ (fun z:P↦T (W z)) (t,x) :=
    T.differentiableAt.comp (t,x) hW
  have hα' : DifferentiableAt ℝ (fun z:P↦α z.2) (t,x) :=
    hα.comp (t,x) differentiableAt_snd
  have hV : DifferentiableAt ℝ (fun z:P↦actualTimeWedge (α z.2)) (t,x) :=
    (actualTimeWedge (E:=E)).differentiableAt.comp (t,x) hα'
  exact hLift.add hV

/-- The precise time-first exterior coefficient. Actual variation equals
dα, so this coefficient is zero without a supplied closed-cylinder witness. -/
theorem actualSignedCylinder_mixed_exterior_zero
    (W:P→A₂) (α:E→A₁) (t:ℝ) (x:E)
    (hW:DifferentiableAt ℝ W (t,x)) (hα:DifferentiableAt ℝ α x)
    (hD:HasDerivAt (fun s:ℝ↦W (s,x)) (extDeriv α x) t)
    (v:Fin 2→E) :
    extDeriv (actualSignedCylinder W α) (t,x) (Fin.cons (1,0) (ι ∘ v))=0 := by
  let B := actualSignedCylinder W α
  have hV : cylinderVertical B t=α := funext (actualSignedCylinder_vertical W α t)
  have hH : (fun s:ℝ↦cylinderHorizontal B s x v)=(fun s:ℝ↦W (s,x) v) :=
    funext (fun s↦congrArg (fun A:A₂↦A v) (actualSignedCylinder_horizontal W α s x))
  rw [cylinder_extDeriv_split B t x (actualSignedCylinder_differentiableAt W α t x hW hα)
    (hV.symm ▸ hα) v,hV,hH]
  have hv : HasDerivAt (fun s:ℝ↦W (s,x) v) (extDeriv α x v) t :=
    (ContinuousAlternatingMap.apply ℝ E ℝ v).hasFDerivAt.comp_hasDerivAt t hD
  rw [hv.deriv,sub_self]

/-- The all-spatial exterior coefficient is the actual slice exterior
derivative, by naturality for the literal horizontal inclusion. -/
theorem actualSignedCylinder_spatial_exterior
    (W:P→A₂) (α:E→A₁) (t:ℝ) (x:E)
    (hW:DifferentiableAt ℝ W (t,x)) (hα:DifferentiableAt ℝ α x)
    (v:Fin 3→E) :
    extDeriv (actualSignedCylinder W α) (t,x) (ι ∘ v)=extDeriv (fun y:E↦W (t,y)) x v := by
  let j : E→P := fun y↦(t,y)
  let B := actualSignedCylinder W α
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have hDj (y:E) : fderiv ℝ j y=ι := by
    exact ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)).fderiv
  have hB : DifferentiableAt ℝ B (j x) := actualSignedCylinder_differentiableAt W α t x hW hα
  have hj₂ : ContDiffAt ℝ 2 j x := hj.contDiffAt.of_le (by
    change ((2:ℕ∞):ℕ∞ω)≤((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  have hP := extDeriv_pullback hB hj₂ (by simp)
  have hEq : (fun y:E↦(B (j y)).compContinuousLinearMap (fderiv ℝ j y))=(fun y:E↦W (t,y)) := by
    funext y
    rw [hDj]
    exact actualSignedCylinder_horizontal W α t y
  rw [hEq,hDj] at hP
  exact (congrArg (fun A:E [⋀^Fin 3]→L[ℝ]ℝ↦A v) hP).symm

#print axioms actualSignedCylinder_eval
#print axioms actualSignedCylinder_vertical
#print axioms actualSignedCylinder_mixed_exterior_zero
#print axioms actualSignedCylinder_spatial_exterior
end CannasHarness.Chapter28ActualSignedMoserCylinder
