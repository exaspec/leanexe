module

public import Library.Numerics.LinearAlgebra.Interval.Channel32.Program
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Interval.Channel32

verified_compile (exports := [chanAffine32]) compiled := [chanAffine32]

end Library.Numerics.LinearAlgebra.Interval.Channel32
