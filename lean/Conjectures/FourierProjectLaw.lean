import Conjectures.FourierProjectSpace

namespace FourierDim.Project
noncomputable section

@[instance_reducible]
def inputs (G : Type) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] : Fintype (Input G) := by
  classical
  exact Fintype.ofInjective (fun x : Input G => (x : G → ZMod 2))
    (fun _ _ h => LinearMap.ext (congrFun h))

end
end FourierDim.Project
