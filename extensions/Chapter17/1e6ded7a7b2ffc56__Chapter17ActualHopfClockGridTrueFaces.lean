import CannasHarness.Chapter17ActualHopfClockGridCoordinates

/-! True tangential evaluation of the same alternating three-form on
all six collapsed faces and the two genuine period-one faces. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

noncomputable section
open Set

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo

def hopfClockGridFacePoint (q : Fin 4) (s : ℝ) (u : Fin 3 → ℝ) : HopfClockPlane :=
  hopfClockGridPoint (Fin.insertNth q s u)

def hopfClockGridFaceFrame (q : Fin 4) : Fin 3 → HopfClockPlane :=
  Fin.removeNth q hopfCubeClockBasis

def hopfClockGridFaceSlot (B : HopfClockPlane → HopfClockAltThree)
    (q : Fin 4) (s : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (B (hopfClockGridFacePoint q s u)) (hopfClockGridFaceFrame q)

def HopfClockGridActualFaceConditions (B : HopfClockPlane → HopfClockAltThree) : Prop :=
  (∀ (t a b c : ℝ) (x u v w : X3) (i : Fin 3), (x i)^2=1 → u i=0 → v i=0 → w i=0 →
    B (t,x) ![(a,u),(b,v),(c,w)] = 0) ∧
    ∀ x : X3, B (1,x) = B (0,x)

theorem hopfClockGridFacePoint_time (s : ℝ) (u : Fin 3 → ℝ) :
    hopfClockGridFacePoint 0 s u = (s,fun i : Fin 3 => 2*u i-1) := by
  apply Prod.ext
  · change Fin.insertNth (α:=fun _ : Fin 4 => ℝ) 0 s u 0 = s
    rw [Fin.insertNth_apply_same]
  · funext i
    change 2*(Fin.insertNth (α:=fun _ : Fin 4 => ℝ) 0 s u i.succ)-1 = 2*u i-1
    rw [← Fin.zero_succAbove i,Fin.insertNth_apply_succAbove]

theorem hopfClockGridFacePoint_spatial (i : Fin 3) (s : ℝ) (u : Fin 3 → ℝ) :
    (hopfClockGridFacePoint i.succ s u).2 i = 2*s-1 := by
  change 2*(Fin.insertNth (α:=fun _ : Fin 4 => ℝ) i.succ s u i.succ)-1 = 2*s-1
  rw [Fin.insertNth_apply_same]

theorem hopfClockGridFaceFrame_spatial_tangent (i j : Fin 3) :
    (hopfClockGridFaceFrame i.succ j).2 i = 0 := by
  change hopfCubeClockComponent i.succ (hopfCubeClockBasis (i.succ.succAbove j)) = 0
  rw [hopfCubeClockComponent_basis, if_neg (Ne.symm (Fin.succAbove_ne i.succ j))]

theorem hopfClockGridFaceSlot_spatial_zero
    (B : HopfClockPlane → HopfClockAltThree) (hB : HopfClockGridActualFaceConditions B)
    (i : Fin 3) (s : ℝ) (u : Fin 3 → ℝ) (hs : (2*s-1)^2=1) :
    hopfClockGridFaceSlot B i.succ s u = 0 := by
  let p := hopfClockGridFacePoint i.succ s u
  let v := hopfClockGridFaceFrame i.succ
  change B (p.1,p.2) v = 0
  have hv : v = ![((v 0).1,(v 0).2),((v 1).1,(v 1).2),((v 2).1,(v 2).2)] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  have hx : (p.2 i)^2=1 := by rw [hopfClockGridFacePoint_spatial i s u]; exact hs
  exact hB.1 p.1 (v 0).1 (v 1).1 (v 2).1 p.2 (v 0).2 (v 1).2 (v 2).2 i hx
    (hopfClockGridFaceFrame_spatial_tangent i 0)
    (hopfClockGridFaceFrame_spatial_tangent i 1)
    (hopfClockGridFaceFrame_spatial_tangent i 2)

theorem hopfClockGridFaceSlot_pair_equal
    (B : HopfClockPlane → HopfClockAltThree) (hB : HopfClockGridActualFaceConditions B)
    (q : Fin 4) (u : Fin 3 → ℝ) :
    hopfClockGridFaceSlot B q 1 u = hopfClockGridFaceSlot B q 0 u := by
  refine Fin.cases ?_ (fun i => ?_) q
  · unfold hopfClockGridFaceSlot
    rw [hopfClockGridFacePoint_time,hopfClockGridFacePoint_time,hB.2]
  · rw [hopfClockGridFaceSlot_spatial_zero B hB i 1 u (by norm_num),
      hopfClockGridFaceSlot_spatial_zero B hB i 0 u (by norm_num)]

theorem hopfActualBeta_has_literal_grid_face_conditions (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField) (hΩ : HopfNativeFiberSkew Ω) :
    HopfClockGridActualFaceConditions (hopfActualCubeBeta A Ω) :=
  ⟨hopfActualCubeBeta_zero_on_spatial_face A Ω hΩ, hopfActualCubeBeta_phase_faces_agree A Ω⟩

#print axioms hopfClockGridFacePoint_time
#print axioms hopfClockGridFacePoint_spatial
#print axioms hopfClockGridFaceFrame_spatial_tangent
#print axioms hopfClockGridFaceSlot_spatial_zero
#print axioms hopfClockGridFaceSlot_pair_equal
#print axioms hopfActualBeta_has_literal_grid_face_conditions

end CannasHarness.Ch17ActualHopf
