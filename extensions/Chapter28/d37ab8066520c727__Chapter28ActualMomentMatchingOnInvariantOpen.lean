import CannasHarness.Chapter28ActualNativeLocalFormTransport
import CannasHarness.Chapter28NativeChartDifferentialConstancy
import CannasHarness.CodexAIGCMomentMaps

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28NativeChartDifferentialConstancy

variable {D G E F M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Restrict the literal smooth original orbit map to an actually
invariant open neighborhood, using the unchanged inherited chart. -/
def actualInvariantOpenOrbit (a : SmoothAction D G E M) (U : Opens M)
    (hU : ∀ (g:G)(x:U),a.action g x.val∈U) (x : U) (g : G) : U :=
  ⟨a.action g x.val,hU g x⟩

theorem actualInvariantOpenOrbit_smooth (a : SmoothAction D G E M) (U : Opens M)
    (hU : ∀ (g:G)(x:U),a.action g x.val∈U) (x : U) :
    ContMDiff IG IM ∞ (actualInvariantOpenOrbit a U hU x) := by
  apply (ContMDiff.subtypeVal_comp_iff U (actualInvariantOpenOrbit a U hU x)).mp
  exact a.smooth.comp (contMDiff_id.prodMk contMDiff_const)

/-- The original fundamental vector is the genuine derivative of
the restricted orbit, under the actual ambient inclusion jet. -/
theorem actualInvariantOpenOrbit_jet (a : SmoothAction D G E M) (U : Opens M)
    (hU : ∀ (g:G)(x:U),a.action g x.val∈U) (x : U) (v : D) :
    (mfderiv IG IM (actualInvariantOpenOrbit a U hU x) (1:G) : D→L[ℝ]E) v=
      a.fundamental v x.val := by
  let j : U→M := Subtype.val
  let o := actualInvariantOpenOrbit a U hU x
  let d : D→L[ℝ]E := mfderiv IG IM o (1:G)
  let p : E→L[ℝ]E := mfderiv IM IM j (o 1)
  have hd : (mfderiv IG IM (j∘o) (1:G) : D→L[ℝ]E)=p.comp d :=
    mfderiv_comp (1:G) ((contMDiff_subtype_val (I:=IM) (n:=∞) (U:=U)).mdifferentiableAt (by simp))
      ((actualInvariantOpenOrbit_smooth a U hU x).mdifferentiableAt (by simp))
  have hp : p=ContinuousLinearMap.id ℝ E := actualNativeOpenSubtype_mfderiv U (o 1)
  have hj : (mfderiv IG IM (j∘o) (1:G) : D→L[ℝ]E)=d :=
    hd.trans ((congrArg (fun T : E→L[ℝ]E↦T.comp d) hp).trans (ContinuousLinearMap.id_comp d))
  exact congrArg (fun T : D→L[ℝ]E↦T v) hj.symm

/-- Natural native generators for the full original action, rather
than a stipulated infinitesimal intertwiner. -/
theorem actualInvariantOpenComparison_fundamental (a : SmoothAction D G E M)
    (b : SmoothAction D G F N) (U : Opens M)
    (hU : ∀ (g:G)(x:U),a.action g x.val∈U)
    (f : U→N) (hf : ContMDiff IM IN ∞ f)
    (he : ∀ g x,f (actualInvariantOpenOrbit a U hU x g)=b.action g (f x))
    (x : U) (v : D) :
    (mfderiv IM IN f x : E→L[ℝ]F) (a.fundamental v x.val)=b.fundamental v (f x) := by
  let o := actualInvariantOpenOrbit a U hU x
  let d : D→L[ℝ]E := mfderiv IG IM o (1:G)
  let p : E→L[ℝ]F := mfderiv IM IN f (o 1)
  let p' : E→L[ℝ]F := mfderiv IM IN f x
  have eo : o 1=x := Subtype.ext (a.one x.val)
  have hC : (mfderiv IG IN (f∘o) (1:G) : D→L[ℝ]F)=p.comp d :=
    mfderiv_comp (1:G) (hf.mdifferentiableAt (by simp))
      ((actualInvariantOpenOrbit_smooth a U hU x).mdifferentiableAt (by simp))
  let J0 (u : U) : E→L[ℝ]F := mfderiv IM IN f u
  have ep : p=p' := by
    change J0 (o 1)=J0 x
    exact congrArg J0 eo
  have fEq : f∘o=(fun g:G↦b.action g (f x)) := funext (fun g↦he g x)
  have h := congrArg (fun T : D→L[ℝ]F↦T v) hC
  change (mfderiv IG IN (f∘o) (1:G) : D→L[ℝ]F) v=p (d v) at h
  have hd : d v=a.fundamental v x.val := actualInvariantOpenOrbit_jet a U hU x v
  rw [fEq,ep,hd] at h
  exact h.symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The differential of the original native moment difference is
zero on the actual open, from the two literal Hamiltonian equations
and the full native comparison form. -/
theorem actualInvariantOpenComparisonMoment_mfderiv (a : SmoothAction D G E M)
    (b : SmoothAction D G F N) (U : Opens M)
    (hU : ∀ (g:G)(x:U),a.action g x.val∈U)
    (f : U→N) (hf : ContMDiff IM IN ∞ f)
    (he : ∀ g x,f (actualInvariantOpenOrbit a U hU x g)=b.action g (f x))
    (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
    (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ)
    (hμ : IsMomentMap a Ω μ) (hν : IsMomentMap b Ψ ν)
    (hForm : Form.pullback (E:=E) (F:=F) f Ψ.form=
      Form.pullback (E:=E) (F:=E) (Subtype.val : U→M) Ω.form)
    (x : U) (v : D) :
    (mfderiv IM IR (fun z : U↦ν (f z) v) x : E→L[ℝ]ℝ)=
      mfderiv IM IR (fun z : U↦μ z.val v) x := by
  let j : U→M := Subtype.val
  let p : E→L[ℝ]F := mfderiv IM IN f x
  let z : E := a.fundamental v x.val
  let m : M→ℝ := fun y↦μ y v
  let n : N→ℝ := fun y↦ν y v
  have hm : ContMDiff IM IR ∞ m := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contMDiff.comp hμ.smooth
  have hn : ContMDiff IN IR ∞ n := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contMDiff.comp hν.smooth
  have hj : MDifferentiableAt IM IM j x := (contMDiff_subtype_val (n:=∞)).mdifferentiableAt (by simp)
  let dj : E→L[ℝ]E := mfderiv IM IM j x
  have hJ : dj=ContinuousLinearMap.id ℝ E := actualNativeOpenSubtype_mfderiv U x
  have e0 : (mfderiv IM IR (m∘j) x : E→L[ℝ]ℝ)=
      (mfderiv IM IR m x.val : E→L[ℝ]ℝ).comp dj :=
    mfderiv_comp x (hm.mdifferentiableAt (by simp)) hj
  have e1 : (mfderiv IM IR (n∘f) x : E→L[ℝ]ℝ)=
      (mfderiv IN IR n (f x) : F→L[ℝ]ℝ).comp p :=
    mfderiv_comp x (hn.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hz : p z=b.fundamental v (f x) :=
    actualInvariantOpenComparison_fundamental a b U hU f hf he x v
  change (mfderiv IM IR (n∘f) x : E→L[ℝ]ℝ)=mfderiv IM IR (m∘j) x
  rw [e0,e1,hJ,ContinuousLinearMap.comp_id]
  apply ContinuousLinearMap.ext
  intro w
  have h := congrArg (fun B : E [⋀^Fin 2]→L[ℝ]ℝ↦B ![z,w])
    ((congrFun hForm x).trans (actualNativeForm_openSubtype_pullback U x Ω.form))
  change Ψ.form (f x) (fun i↦p (![z,w] i))=Ω.form x.val ![z,w] at h
  have hv : (fun i↦p (![z,w] i))=![p z,p w] := by
    funext i
    fin_cases i <;> rfl
  rw [hv,hz] at h
  exact (hν.hamiltonian v (f x) (p w)).trans (h.trans (hμ.hamiltonian v x.val w).symm)

/-- On a genuinely preconnected original open, equality at one
center fixes the full Lie-dual moment, not just interior values. -/
theorem actualInvariantOpenComparisonMoment_eq (a : SmoothAction D G E M)
    (b : SmoothAction D G F N) (U : Opens M) [PreconnectedSpace U]
    (hU : ∀ (g:G)(x:U),a.action g x.val∈U)
    (f : U→N) (hf : ContMDiff IM IN ∞ f)
    (he : ∀ g x,f (actualInvariantOpenOrbit a U hU x g)=b.action g (f x))
    (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
    (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ)
    (hμ : IsMomentMap a Ω μ) (hν : IsMomentMap b Ψ ν)
    (hForm : Form.pullback (E:=E) (F:=F) f Ψ.form=
      Form.pullback (E:=E) (F:=E) (Subtype.val : U→M) Ω.form)
    (c : U) (hc : ν (f c)=μ c.val) :
    ∀ x : U,ν (f x)=μ x.val := by
  intro x
  apply ContinuousLinearMap.ext
  intro v
  let f0 : U→ℝ := fun z↦ν (f z) v
  let f1 : U→ℝ := fun z↦μ z.val v
  have hs0 : ContMDiff IM IR ∞ f0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contMDiff.comp (hν.smooth.comp hf)
  have hs1 : ContMDiff IM IR ∞ f1 :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contMDiff.comp (hμ.smooth.comp contMDiff_subtype_val)
  have hC := actualNative_eq_of_mfderiv_eq_at_base f0 f1 (hs0.of_le (by simp)) (hs1.of_le (by simp))
    (fun y↦actualInvariantOpenComparisonMoment_mfderiv a b U hU f hf he Ω Ψ μ ν hμ hν hForm y v)
    c (congrArg (fun A : D→L[ℝ]ℝ↦A v) hc)
  exact congrFun hC x

end CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen
