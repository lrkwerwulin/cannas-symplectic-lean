import CannasHarness.HW23ActualCartanDifferential

/-! The true exterior derivative on a real time-product, evaluated on one
time vector followed by horizontal vectors. Ordinary analytic slice
equalities suffice; no abstract Cartan, product-form, or Lie derivative
identity is a dependency. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open Filter Topology
open scoped BigOperators
namespace CannasHarness.HW23

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def flowTimeVector (E : Type*) [Zero E] : ℝ × E := (1,0)

def flowHorizontal (v : E) : ℝ × E := (0,v)

def oneTimeTuple {n : ℕ} (v : Fin n → E) : Fin (n+1) → ℝ × E :=
  Fin.cons (flowTimeVector E) (flowHorizontal ∘ v)

theorem fderiv_restrict_flowTime (f : ℝ × E → F) (t : ℝ) (p : E)
    (hf : DifferentiableAt ℝ f (t,p)) :
    fderiv ℝ f (t,p) (flowTimeVector E) = fderiv ℝ (fun s : ℝ => f (s,p)) t 1 := by
  have hx : HasFDerivAt (fun s : ℝ => (s,p))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) t :=
    (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const p t)
  have h := (hf.hasFDerivAt.comp t hx).fderiv
  exact (congrArg (fun L : ℝ →L[ℝ] F => L 1) h).symm

theorem fderiv_restrict_flowHorizontal (f : ℝ × E → F) (t : ℝ) (p v : E)
    (hf : DifferentiableAt ℝ f (t,p)) :
    fderiv ℝ f (t,p) (flowHorizontal v) = fderiv ℝ (fun u : E => f (t,u)) p v := by
  have hx : HasFDerivAt (fun u : E => (t,u))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p)
  have h := (hf.hasFDerivAt.comp p hx).fderiv
  exact (congrArg (fun L : E →L[ℝ] F => L v) h).symm

omit [NormedSpace ℝ E] in
theorem oneTimeTuple_remove_zero {n : ℕ} (v : Fin n → E) :
    (0 : Fin (n+1)).removeNth (oneTimeTuple v) = flowHorizontal ∘ v := by
  rw [Fin.removeNth_zero,oneTimeTuple,Fin.tail_cons]

omit [NormedSpace ℝ E] in
theorem oneTimeTuple_remove_succ {n : ℕ} (v : Fin (n+1) → E) (i : Fin (n+1)) :
    i.succ.removeNth (oneTimeTuple v) = oneTimeTuple (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [Fin.removeNth_apply,Fin.succ_succAbove_zero,oneTimeTuple,Fin.cons_zero]
  · rw [Fin.removeNth_apply,Fin.succ_succAbove_succ]
    rfl

theorem derivative_oneTimeTuple_zeroDegree (ω : ℝ × E → (ℝ × E) [⋀^Fin 0]→L[ℝ] ℝ)
    (p : E) (hw : DifferentiableAt ℝ ω (0,p))
    (h0 : (fun t : ℝ => ω (t,p) (fun i => Fin.elim0 i)) =ᶠ[𝓝 0]
      fun _ => ω (0,p) (fun i => Fin.elim0 i)) :
    extDeriv ω (0,p) (oneTimeTuple (fun i => Fin.elim0 i)) = 0 := by
  rw [extDeriv_apply hw,Fin.sum_univ_one]
  let v : Fin 0 → E := fun i => Fin.elim0 i
  have e : (0 : Fin 1).removeNth (oneTimeTuple v) = fun i => Fin.elim0 i := by
    funext i; exact Fin.elim0 i
  rw [e]
  let f := fun x : ℝ × E => ω x (fun i => Fin.elim0 i)
  have hd : DifferentiableAt ℝ f (0,p) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ (fun i => Fin.elim0 i)).differentiableAt.comp _ hw
  change (-1:ℤ)^0 • fderiv ℝ f (0,p) (flowTimeVector E) = 0
  rw [fderiv_restrict_flowTime f 0 p hd]
  have he : fderiv ℝ (fun t => f (t,p)) 0 =
      fderiv ℝ (fun _ : ℝ => f (0,p)) 0 := h0.fderiv_eq
  rw [he,(hasFDerivAt_const (f (0,p)) (0:ℝ)).fderiv]
  simp

theorem derivative_oneTimeTuple_succ (n : ℕ)
    (ω : ℝ × E → (ℝ × E) [⋀^Fin (n+1)]→L[ℝ] ℝ) (α : E → E [⋀^Fin n]→L[ℝ] ℝ)
    (p : E) (hw : DifferentiableAt ℝ ω (0,p)) (ha : DifferentiableAt ℝ α p)
    (v : Fin (n+1) → E)
    (h0 : (fun t : ℝ => ω (t,p) (flowHorizontal ∘ v)) =ᶠ[𝓝 0]
      fun _ => ω (0,p) (flowHorizontal ∘ v))
    (hT : ∀ w : Fin n → E, (fun u : E => ω (0,u) (oneTimeTuple w)) =ᶠ[𝓝 p] fun u => α u w) :
    extDeriv ω (0,p) (oneTimeTuple v) = -extDeriv α p v := by
  rw [extDeriv_apply hw,extDeriv_apply ha,Fin.sum_univ_succ,oneTimeTuple_remove_zero]
  let f := fun x : ℝ × E => ω x (flowHorizontal ∘ v)
  have hF : DifferentiableAt ℝ f (0,p) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ (flowHorizontal ∘ v)).differentiableAt.comp _ hw
  have hz : fderiv ℝ f (0,p) (flowTimeVector E) = 0 := by
    rw [fderiv_restrict_flowTime f 0 p hF]
    have he : fderiv ℝ (fun t => f (t,p)) 0 =
        fderiv ℝ (fun _ : ℝ => f (0,p)) 0 := h0.fderiv_eq
    rw [he,(hasFDerivAt_const (f (0,p)) (0:ℝ)).fderiv]
    rfl
  have hFirst : fderiv ℝ (fun x => ω x (flowHorizontal ∘ v)) (0,p) (oneTimeTuple v 0) = 0 := hz
  rw [hFirst,smul_zero,zero_add,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [oneTimeTuple_remove_succ]
  let g := fun x : ℝ × E => ω x (oneTimeTuple (i.removeNth v))
  have hG : DifferentiableAt ℝ g (0,p) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ (oneTimeTuple (i.removeNth v))).differentiableAt.comp _ hw
  change (-1:ℤ)^(i.val+1) • fderiv ℝ g (0,p) (flowHorizontal (v i)) = _
  rw [fderiv_restrict_flowHorizontal g 0 p (v i) hG]
  have he : fderiv ℝ (fun u => g (0,u)) p =
      fderiv ℝ (fun u => α u (i.removeNth v)) p := (hT (i.removeNth v)).fderiv_eq
  rw [he,pow_succ,mul_neg_one,neg_smul]

#print axioms fderiv_restrict_flowTime
#print axioms fderiv_restrict_flowHorizontal
#print axioms oneTimeTuple_remove_zero
#print axioms oneTimeTuple_remove_succ
#print axioms derivative_oneTimeTuple_zeroDegree
#print axioms derivative_oneTimeTuple_succ

end CannasHarness.HW23
