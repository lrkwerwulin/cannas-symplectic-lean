import CannasHarness.HW23DegreeTwoSeparation

/-! Natural comparison of the genuine degree-two output, using
alternating pullback only to compare evaluations, and separation to
upgrade to equality of exterior elements. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open ExteriorAlgebra ContinuousAlternatingMap
open scoped BigOperators
namespace CannasHarness.HW23

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exteriorMap_homogeneous {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U →ₗ[ℝ] V)
    {k : ℕ} {a : EA U} (ha : a ∈ ⋀[ℝ]^k U) :
    ExteriorAlgebra.map f a ∈ ⋀[ℝ]^k V := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [(ExteriorAlgebra.map f).commutes]
    change algebraMap ℝ _ r ∈ _ ^ 0
    rw [pow_zero]
    exact Submodule.algebraMap_mem r
  | add x y k _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | mem_mul x hx k y _ ih =>
    obtain ⟨u,rfl⟩ := hx
    rw [map_mul,ExteriorAlgebra.map_apply_ι]
    have hh : ι ℝ (f u) ∈ ⋀[ℝ]^1 V := by
      unfold exteriorPower
      rw [pow_one]
      exact ⟨f u,rfl⟩
    simpa [Nat.add_comm] using fibre_wedge hh ih

theorem augment_natural {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U →ₗ[ℝ] V) (a : EA U) :
    algebraMapInv (ExteriorAlgebra.map f a) = algebraMapInv a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [(ExteriorAlgebra.map f).commutes,algebraMapInv]
  | ι w => simp [algebraMapInv]
  | add a b ha hb => simp [ha,hb]
  | mul a b ha hb => simp [ha,hb]

theorem evaluateTwo_pull (f : E →ₗ[ℝ] F) (u v : E) (a : EA (Module.Dual ℝ F)) :
    evaluateTwo u v (ExteriorAlgebra.map f.dualMap a) =
      evaluateTwo (f u) (f v) a := by
  have h (q : E) : (evalVector q).comp f.dualMap = evalVector (f q) := by
    ext w
    rfl
  change algebraMapInv (fibreInsert (evalVector v) (fibreInsert (evalVector u)
    (ExteriorAlgebra.map f.dualMap a))) =
    algebraMapInv (fibreInsert (evalVector (f v)) (fibreInsert (evalVector (f u)) a))
  rw [← fibreInsert_natural, h, ← fibreInsert_natural, h, augment_natural]

def pullCovector (g : E → F) (w : F → F →L[ℝ] ℝ) (q : E) : E →L[ℝ] ℝ :=
  (w (g q)).comp (fderiv ℝ g q)

theorem pullCovector_alt (g : E → F) (w : F → F →L[ℝ] ℝ) (q : E) :
    ofSubsingleton ℝ E ℝ (0 : Fin 1) (pullCovector g w q) =
      (ofSubsingleton ℝ F ℝ (0 : Fin 1) (w (g q))).compContinuousLinearMap (fderiv ℝ g q) := by
  ext v
  rfl

theorem localOneD_natural {J K : Type*} [Fintype J] [Fintype K]
    (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (he : ∀ v : E, ∑ i, ε i v • e i = v)
    (f : K → F) (φ : K → F →L[ℝ] ℝ)
    (hf : ∀ v : F, ∑ i, φ i v • f i = v)
    (g : E → F) (w : F → F →L[ℝ] ℝ) (p : E)
    (hg : ContDiffAt ℝ 2 g p) (hw : DifferentiableAt ℝ w (g p)) :
    localOneD e ε (pullCovector g w) p =
      ExteriorAlgebra.map (fderiv ℝ g p).toLinearMap.dualMap (localOneD f φ w (g p)) := by
  have hp : DifferentiableAt ℝ (pullCovector g w) p := by
    have h₁ : DifferentiableAt ℝ (fun p => w (g p)) p := hw.comp p (hg.differentiableAt (by simp))
    have h₂ : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact h₁.clm_comp h₂
  apply evaluateTwo_separates e ε he (localOneD_degree e ε _ _)
    (exteriorMap_homogeneous _ (localOneD_degree f φ w (g p)))
  intro u v
  let uv : Fin 2 → E := fun i => if i = 0 then u else v
  let ω₁ := fun q : F => ofSubsingleton ℝ F ℝ (0 : Fin 1) (w q)
  let L := ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ) (0 : Fin 1)
  have hw' : DifferentiableAt ℝ ω₁ (g p) := L.toContinuousLinearEquiv.differentiableAt.comp (g p) hw
  have hpb := extDeriv_pullback hw' hg (by simp)
  have hcard : (fun q : E => ofSubsingleton ℝ E ℝ (0 : Fin 1) (pullCovector g w q)) =
      fun q => (ω₁ (g q)).compContinuousLinearMap (fderiv ℝ g q) :=
    funext (pullCovector_alt g w)
  calc
    _ = extDeriv (fun q => ofSubsingleton ℝ E ℝ (0 : Fin 1) (pullCovector g w q)) p uv := by
       simpa [uv] using localOneD_matches_extDeriv e ε he _ p hp uv
    _ = extDeriv ω₁ (g p) ((fderiv ℝ g p) ∘ uv) := by
       rw [hcard,hpb]
       rfl
    _ = _ := by
       rw [evaluateTwo_pull]
       simpa [uv] using (localOneD_matches_extDeriv f φ hf w (g p) hw
         ((fderiv ℝ g p) ∘ uv)).symm

#print axioms exteriorMap_homogeneous
#print axioms augment_natural
#print axioms evaluateTwo_pull
#print axioms pullCovector_alt
#print axioms localOneD_natural

end CannasHarness.HW23
