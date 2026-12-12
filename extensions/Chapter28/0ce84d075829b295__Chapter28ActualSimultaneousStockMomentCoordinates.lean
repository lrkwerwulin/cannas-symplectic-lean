import CannasHarness.Chapter28ActualEquivariantMomentumInverse
import CannasHarness.Chapter28ActualStockAxisGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSimultaneousStockMomentCoordinates
open CannasHarness.Chapter28ActualAxisMomentFactor
open CannasHarness.Chapter28ActualAxisFactorInvariance
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualAdjustedMomentDerivative
open CannasHarness.Chapter28ActualEquivariantMomentumInverse

variable {K Y Y':Type} [Fintype K] [DecidableEq K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
local notation "W" => (K→ℂ)
local notation "V" => Y×W
local notation "V'" => Y'×W
local notation "A₂" => (V [⋀^Fin 2]→L[ℝ]ℝ)
local notation "C" => (K→Circle)
local notation "eₐ" => actualStockMomentAxisInclude (Y:=Y)
local notation "dₐ" => actualStockMomentAxisProject (Y:=Y)
local notation "T" => actualStockTransverseRotation Y
local notation "T'" => actualStockTransverseRotation Y'
local notation "IM" => 𝓘(ℝ,V)
local notation "IN" => 𝓘(ℝ,V')

/-- Simultaneous actual free and collapsed stock moment coordinates.
From the true Hamiltonian differentials (not a quadratic readout), original
form invariance and positive center axes, construct a native smooth local
inverse on one actual invariant open ball. The original active moments
become the literal negative standard squared norms there, with unit
coefficient. The free components are the literal original free moments
up to their true center value. -/
theorem exists_actualSimultaneousStockMomentCoordinates
    (U:Set V) (hU:IsOpen U) (h0:(0:V)∈U)
    (Ω:V→A₂) (hΩ:ContDiffOn ℝ ∞ Ω U)
    (hΩInv:∀c:C,∀x∈U,∀u v:V,(Ω (T c x)) ![T c u,T c v]=(Ω x) ![u,v])
    (F:V→Y') (hF:ContDiffOn ℝ ∞ F U) (hFInv:∀c:C,∀x∈U,F (T c x)=F x)
    (L:Y≃L[ℝ]Y') (hL:∀y:Y,fderiv ℝ F 0 (y,0)=L y)
    (μ:K→V→ℝ) (hμ:∀i,ContDiffOn ℝ ∞ (μ i) U) (a:K→ℝ) (ha:∀i,0<a i)
    (hSign:∀i,0<(Ω 0) ![eₐ i 1,eₐ i Complex.I])
    (hHam:∀i,∀x∈U,∀v:V,fderiv ℝ (μ i) x v=(Ω x) ![a i•eₐ i (Complex.I*(dₐ i x)),v]) :
    ∃ r>0,∃ e:PartialDiffeomorph IM IN V V' ∞,
      e.source=ball 0 r ∧ e.source⊆U ∧ (e 0:V')=0 ∧ (e.symm 0:V)=0 ∧
      (∀c:C,∀x∈e.source,T c x∈e.source ∧ e (T c x)=T' c (e x)) ∧
      (∀c:C,∀y∈e.target,T' c y∈e.target ∧ e.symm (T' c y)=T c (e.symm y)) ∧
      (∀x∈e.source,(e x).1=F x-F 0 ∧ ∀i,μ i x=μ i 0-Complex.normSq ((e x).2 i)) ∧
      ∀y∈e.target,F (e.symm y)=F 0+y.1 ∧ ∀i,μ i (e.symm y)=μ i 0-Complex.normSq (y.2 i) := by
  obtain ⟨s,hs,hsU⟩ := Metric.isOpen_iff.mp hU 0 h0
  let D : Set V := closedBall 0 (s/2)
  have hDU : D⊆U := (Metric.closedBall_subset_ball (half_lt_self hs)).trans hsU
  have hD0 : (0:V)∈interior D := Metric.ball_subset_interior_closedBall (mem_ball_self (half_pos hs))
  have hAxis (i:K) (x:V) (hx:x∈D) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      actualMomentAxisLine (eₐ i) (dₐ i) (x,t)∈D :=
    actualStockMomentAxisLine_mem_closedBall i (s/2) (half_pos hs).le x hx t ht
  let b : K→V→ℝ := fun i↦actualAxisMomentCoefficient (eₐ i) (dₐ i) (a i) Ω
  have hb (i:K) : ContDiffOn ℝ ∞ (b i) D :=
    actualAxisMomentCoefficient_smooth _ _ _ _ D isClosed_closedBall (convex_closedBall 0 (s/2))
      ⟨0,hD0⟩ (hΩ.mono hDU) (hAxis i)
  have hb0 (i:K) : 0<b i 0 := by
    change 0<actualAxisMomentCoefficient (eₐ i) (dₐ i) (a i) Ω 0
    rw [actualAxisMomentCoefficient_center]
    exact mul_pos (half_pos (ha i)) (hSign i)
  have hbInv (c:C) (i:K) (x:V) (hx:x∈D) : b i (T c x)=b i x :=
    actualAxisMomentCoefficient_invariant _ _ _ _ D (hAxis i) (T c) (c i:ℂ) (Circle.normSq_coe (c i))
      (actualStockMomentAxisInclude_rotates c i)
      (fun y↦actualStockTransverseRotation_axis c y i) (fun p hp↦hΩInv c p (hDU hp)) hx
  have hFactor (i:K) (x:V) (hx:x∈D) : μ i x=μ i 0-b i x*Complex.normSq (x.2 i) :=
    actualMoment_eq_signed_axis_factor (eₐ i) (dₐ i) (actualStockMomentAxisProject_include (Y:=Y) i)
      (a i) Ω (μ i) U D hU hDU (convex_closedBall 0 (s/2)) (interior_subset hD0)
      (hΩ.continuousOn.mono hDU) (hμ i) (hAxis i) (fun p hp↦hHam i p (hDU hp)) hx
  let O : Set V := interior D∩ ⋂i:K,(interior D∩(b i)⁻¹' Ioi (0:ℝ))
  have hO : IsOpen O := isOpen_interior.inter
    (isOpen_iInter_of_finite (fun i↦((hb i).mono interior_subset).continuousOn.isOpen_inter_preimage
      isOpen_interior isOpen_Ioi))
  have hO0 : (0:V)∈O := ⟨hD0,mem_iInter.mpr (fun i↦⟨hD0,hb0 i⟩)⟩
  have hOD : O⊆D := fun _ hx↦interior_subset hx.1
  have hbP (i:K) (x:V) (hx:x∈O) : 0<b i x := ((mem_iInter.mp hx.2) i).2
  let f := actualAdjustedMomentCoordinates F b
  have hf : ContDiffOn ℝ ∞ f O :=
    actualAdjustedMomentCoordinates_smoothOn F b O (hF.mono (hOD.trans hDU))
      (fun i↦(hb i).mono hOD) hbP
  have hfD := actualAdjustedMomentCoordinates_hasFDerivAt F b (hF.contDiffAt (hU.mem_nhds h0))
    (fun i↦((hb i).mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hD0)) hb0 L hL
  have hfEq (c:C) (x:V) (hx:x∈O) : f (T c x)=T' c (f x) := by
    apply Prod.ext
    · change F (T c x)-F 0=F x-F 0
      rw [hFInv c x (hDU (hOD hx))]
    · funext i
      change Real.sqrt (b i (T c x))•((T c x).2 i)=
        (c i:ℂ)*(Real.sqrt (b i x)•x.2 i)
      rw [hbInv c i x (hOD hx),actualStockTransverseRotation_axis]
      simp only [Complex.real_smul]
      ring
  obtain ⟨r,hr,e,heS,heO,he,hFwd,hBack⟩ := exists_actualEquivariantMomentumInverse
    (G:=C) f _ O hO hO0 hf hfD (fun c↦T c) (fun c↦T' c) (actualStockTransverseRotation_norm (Y:=Y)) hfEq
  have he0 : e 0=0 := (congrFun he 0).trans (actualAdjustedMomentCoordinates_center F b)
  have he0s : (0:V)∈e.source := heS.symm ▸ (mem_ball_self hr)
  have he0i : e.symm 0=0 := he0 ▸ e.left_inv he0s
  have hRead (x:V) (hx:x∈e.source) :
      (e x).1=F x-F 0 ∧ ∀i,μ i x=μ i 0-Complex.normSq ((e x).2 i) := by
    have heq := congrFun he x
    rw [heq]
    refine ⟨rfl,?_⟩
    intro i
    change μ i x=μ i 0-Complex.normSq (Real.sqrt (b i x)•x.2 i)
    rw [Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal,Real.mul_self_sqrt (hbP i x (heO hx)).le]
    exact hFactor i x (hOD (heO hx))
  refine ⟨r,hr,e,heS,heO.trans (hOD.trans hDU),he0,he0i,hFwd,hBack,hRead,?_⟩
  intro y hy
  have hh := hRead (e.symm y) (e.map_target hy)
  have hy' : (e:V→V') (e.symm y)=y := e.right_inv hy
  refine ⟨?_,?_⟩
  · have h := hh.1.symm.trans (congrArg Prod.fst hy')
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  · intro i
    exact (hh.2 i).trans (congrArg (fun p:V'↦μ i 0-Complex.normSq (p.2 i)) hy')

#print axioms exists_actualSimultaneousStockMomentCoordinates
end CannasHarness.Chapter28ActualSimultaneousStockMomentCoordinates
