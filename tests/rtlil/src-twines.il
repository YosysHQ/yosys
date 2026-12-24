autoidx 1
metadata
  twines
    root 1055 "everything.v"
    suffix 1056 1055 ":1.1-1.10"
    suffix 1057 1055 ":2.5-2.8"
    root 1058 "tiny"
  end
  srcs
    set 0 1056 1057
  end
end
attribute \src "$0"  # everything.v:1.1-1.10|everything.v:2.5-2.8
module $pub@1058  # \tiny
  attribute \src "@1056"  # everything.v:1.1-1.10
  wire input 1 \a
  attribute \src "@1057"  # everything.v:2.5-2.8
  wire output 2 \b
  connect \b \a
end
