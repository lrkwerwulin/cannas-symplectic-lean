import CannasHarness.Chapter28ActualSimultaneousStockMomentCoordinates

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6400000
noncomputable section
open Set Metric ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.RawActualSimultaneousStockMomentCoordinates
open CannasHarness.Chapter28ActualAdjustedMomentDerivative
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualSimultaneousStockMomentCoordinates

local notation "S" => ((Fin 1)→ℂ)
local notation "V" => ℝ×S
local notation "A₂" => (V [⋀^Fin 2]→L[ℝ]ℝ)
local notation "T" => actualStockTransverseRotation ℝ
local notation "Eₐ" => actualStockMomentAxisInclude (Y:=ℝ)
local notation "Dₐ" => actualStockMomentAxisProject (Y:=ℝ)
local notation "IM" => 𝓘(ℝ,V)

def rawFreeAxisWithMixing (x:V) : ℝ := x.1+(x.2 0).re

def rawFreeAxisLinear : V→L[ℝ]ℝ :=
  ContinuousLinearMap.fst ℝ ℝ S+Complex.reCLM.comp (Dₐ 0)

/-- The true Jacobian retains the nonzero original normal-to-free
off-diagonal term and the legitimate factor √4=2. -/
theorem rawActualMixedNonzeroJacobian (x:V) :
    (fderiv ℝ (actualAdjustedMomentCoordinates rawFreeAxisWithMixing (fun _ : Fin 1↦fun _ : V↦4)) 0 x).1=
      x.1+(x.2 0).re ∧
    (fderiv ℝ (actualAdjustedMomentCoordinates rawFreeAxisWithMixing (fun _ : Fin 1↦fun _ : V↦4)) 0 x).2 0=
      (2:ℝ)•x.2 0 := by
  have hL (y:ℝ) : fderiv ℝ rawFreeAxisWithMixing 0 (y,0)=y := by
    change fderiv ℝ (rawFreeAxisLinear:V→ℝ) 0 (y,0)=y
    rw [rawFreeAxisLinear.fderiv]
    simp [rawFreeAxisLinear]
  have h := actualAdjustedMomentCoordinates_hasFDerivAt rawFreeAxisWithMixing
    (fun _ : Fin 1↦fun _ : V↦(4:ℝ))
    (rawFreeAxisLinear.contDiff.contDiffAt) (fun _↦contDiffAt_const) (fun _↦by norm_num)
    (ContinuousLinearEquiv.refl ℝ ℝ) hL
  rw [h.fderiv]
  constructor
  · change x.1+fderiv ℝ rawFreeAxisWithMixing 0 (0,x.2)=x.1+(x.2 0).re
    have he : rawFreeAxisWithMixing=(rawFreeAxisLinear:V→ℝ) := rfl
    rw [he,rawFreeAxisLinear.fderiv]
    simp [rawFreeAxisLinear]
  · change Real.sqrt 4•x.2 0=(2:ℝ)•x.2 0
    have hs : Real.sqrt (4:ℝ)=2 := by
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq_eq_abs]
      norm_num
    rw [hs]

/-- Instantiate the actual Hamiltonian input on a solid finite-stock
neighborhood. The output must be a real native coordinate chart with
the prescribed original signed moment exactly on its own target. -/
theorem rawActualOneAxisNativeInverse
    (Ω:V→A₂) (μ:V→ℝ) (U:Set V) (hU:IsOpen U) (h0:(0:V)∈U)
    (hΩ:ContDiffOn ℝ ∞ Ω U) (hμ:ContDiffOn ℝ ∞ μ U)
    (hInv:∀c:Fin 1→Circle,∀x∈U,∀u v:V,(Ω (T c x)) ![T c u,T c v]=(Ω x) ![u,v])
    (hP:0<(Ω 0) ![Eₐ 0 1,Eₐ 0 Complex.I])
    (hHam:∀x∈U,∀v:V,fderiv ℝ μ x v=(Ω x) ![(2:ℝ)•Eₐ 0 (Complex.I*(Dₐ 0 x)),v]) :
    ∃ e:PartialDiffeomorph IM IM V V ∞,
      e 0=0 ∧ e.symm 0=0 ∧ ∀ y∈e.target,(e.symm y).1=y.1 ∧
        μ (e.symm y)=μ 0-Complex.normSq (y.2 0) := by
  let f := ContinuousLinearMap.fst ℝ ℝ S
  have hf : ContDiffOn ℝ ∞ (f:V→ℝ) U := f.contDiff.contDiffOn
  have hFi (c:Fin 1→Circle) (x:V) (_hx:x∈U) : f (T c x)=f x := rfl
  have hJet (y:ℝ) : fderiv ℝ (f:V→ℝ) 0 (y,0)=ContinuousLinearEquiv.refl ℝ ℝ y := by
    rw [f.fderiv]
    rfl
  have h0i (i:Fin 1) : i=0 := Subsingleton.elim _ _
  obtain ⟨_,_,e,_,_,he0,he0',_,_,_,hRead⟩ := exists_actualSimultaneousStockMomentCoordinates
    U hU h0 Ω hΩ hInv f hf hFi (ContinuousLinearEquiv.refl ℝ ℝ) hJet
    (fun _↦μ) (fun _↦hμ) (fun _↦2) (fun _↦by norm_num)
    (fun i↦by rw [h0i i]; exact hP)
    (fun i x hx v↦by rw [h0i i]; exact hHam x hx v)
  refine ⟨e,he0,he0',?_⟩
  intro y hy
  have h := hRead y hy
  exact ⟨by simpa [f] using h.1,h.2 0⟩

#print axioms rawActualMixedNonzeroJacobian
#print axioms rawActualOneAxisNativeInverse
end CannasHarness.RawActualSimultaneousStockMomentCoordinates
